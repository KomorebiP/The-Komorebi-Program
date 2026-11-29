"""Independent, bounded recursive-descent source parser. Author: Komorebi P.

No producer parser, normalizer, guard builder or evaluator is imported.
The language and precedence are specified in PROOFS.md. Spans count Unicode
characters; OEIS sequence offsets are separate integer fields.
"""
from dataclasses import dataclass
from fractions import Fraction


class Rejected(ValueError):
    pass


FUNCTIONS = {
    'sqrt': ('sqrt', 1), 'floor': ('floor', 1),
    'ceil': ('ceil', 1), 'ceiling': ('ceil', 1),
    'fibonacci': ('fib', 1), 'fib': ('fib', 1),
    'binomial': ('binomial', 2), 'binom': ('binomial', 2),
    'factorial': ('factorial', 1),
}
RESERVED = set(FUNCTIONS) | {
    'n', 'k', 'a', 'where', 'for', 'c', 'abs', 'gcd', 'lcm', 'min',
    'max', 'isqrt', 'catalan', 'sigma', 'eulerphi', 'mu', 'moebius',
    'mobius', 'omega', 'bigomega',
}
UNCERTAIN = ('conjectur', 'empirical', 'guess', 'apparently', 'seems',
             'assuming', 'probably', 'approximately', 'asymptotic', 'heuristic')
END = '\x00'


def words(text):
    word = ''
    for char in text.casefold() + ' ':
        if char.isalpha():
            word += char
        elif word:
            yield word
            word = ''


def uncertain(text):
    return any(any(w.startswith(p) if p in ('conjectur', 'guess') else w == p
                   for p in UNCERTAIN) for w in words(text))


@dataclass(frozen=True)
class Token:
    text: str
    start: int
    end: int


def lex(text):
    """Character scanner, independent of the producer's regular-expression lexer."""
    if len(text) > 4096:
        raise Rejected('source length cap')
    result = []
    i = 0
    while i < len(text):
        c = text[i]
        if c.isspace():
            i += 1
            continue
        start = i
        if c in '0123456789':
            while i < len(text) and text[i] in '0123456789':
                i += 1
            if i < len(text) and text[i] == '.':
                i += 1
                decimal_start = i
                while i < len(text) and text[i] in '0123456789':
                    i += 1
                if i == decimal_start:
                    raise Rejected('decimal requires fractional digits')
            if i - start > 256:
                raise Rejected('numeric literal cap')
        elif c.isascii() and (c.isalpha() or c == '_'):
            i += 1
            while i < len(text) and text[i].isascii() and (text[i].isalnum() or text[i] == '_'):
                i += 1
        elif text[i:i+2] in ('**', '>='):
            i += 2
        elif c in '+-*/%^(),!=>':
            i += 1
        else:
            raise Rejected('unsupported character at ' + str(i))
        result.append(Token(text[start:i], start, i))
        if len(result) > 512:
            raise Rejected('token cap')
    result.append(Token(END, len(text), len(text)))
    return result


def source_math(body):
    """Separate attribution without treating arbitrary trailing prose as a comment."""
    if not isinstance(body, str) or len(body) > 4096 or uncertain(body):
        raise Rejected('source type, size or uncertainty')
    depth = 0
    cut = len(body)
    for i, char in enumerate(body):
        if char == '(':
            depth += 1
        elif char == ')':
            depth -= 1
        elif char == '-' and depth == 0 and i and body[i-1].isspace():
            j = i + 1
            if j < len(body) and body[j].isspace():
                while j < len(body) and body[j].isspace():
                    j += 1
                if j < len(body) and body[j] == '_' and body.find('_', j+1) > j+1:
                    cut = i
                    break
    text = body[:cut].strip()
    # A literal scope-end marker belongs to metadata; no other suffix is dropped.
    if text.endswith('.'):
        text = text[:-1].rstrip()
    if text.casefold().endswith('(end)'):
        text = text[:-5].rstrip()
    return text, body[cut:]


def walk(tree):
    yield tree
    for child in tree[1:]:
        if isinstance(child, list):
            yield from walk(child)


class Parser:
    def __init__(self, text):
        self.tokens = lex(text)
        self.position = 0
        self.depth = 0

    def peek(self):
        return self.tokens[self.position].text

    def take(self, expected=None):
        token = self.tokens[self.position]
        if expected is not None and token.text.casefold() != expected.casefold():
            raise Rejected('expected ' + expected)
        if token.text == END:
            raise Rejected('unexpected end of expression')
        self.position += 1
        return token.text

    def expression(self):
        tree = self.product()
        while self.peek() in ('+', '-'):
            operator = self.take()
            tree = ['add' if operator == '+' else 'sub', tree, self.product()]
        return tree

    def product(self):
        tree = self.unary()
        while True:
            op = self.peek()
            if op in ('*', '/', '%'):
                self.take()
                tree = [{'*': 'mul', '/': 'div', '%': 'mod'}[op], tree, self.unary()]
            elif op == '(' or op[:1] in '0123456789' or (op != END and op.casefold() not in ('where', 'for') and (op[0].isalpha() or op[0] == '_')):
                tree = ['mul', tree, self.unary()]
            else:
                return tree

    def unary(self):
        self.depth += 1
        try:
            if self.depth > 40:
                raise Rejected('recursive expression depth cap')
            if self.peek() in ('+', '-'):
                sign = self.take()
                child = self.unary()
                return ['neg', child] if sign == '-' else child
            tree = self.postfix()
            if self.peek() in ('^', '**'):
                self.take()
                tree = ['pow', tree, self.unary()]
            return tree
        finally:
            self.depth -= 1

    def postfix(self):
        tree = self.primary()
        while self.peek() == '!':
            self.take()
            tree = ['call', 'factorial', tree]
        return tree

    def primary(self):
        text = self.take()
        if text == '(':
            tree = self.expression()
            self.take(')')
            return tree
        if text[0] in '0123456789':
            value = Fraction(text)
            return ['const', value.numerator, value.denominator]
        if text == 'n':
            return ['n']
        if text.casefold() in FUNCTIONS:
            canonical, arity = FUNCTIONS[text.casefold()]
            self.take('(')
            args = [self.expression()]
            while self.peek() == ',':
                self.take()
                args.append(self.expression())
            self.take(')')
            if len(args) != arity:
                raise Rejected('function arity')
            return ['call', canonical, *args]
        if text[0].isascii() and (text[0].isalpha() or text[0] == '_'):
            if self.peek() == '(':
                raise Rejected('unknown or alias function call')
            return ['symbol', text]
        raise Rejected('primary expression required')


def parse_declaration(body, offset):
    if type(offset) is not int or offset < 0:
        raise Rejected('archived offset must be a nonnegative integer')
    text, attribution = source_math(body)
    parser = Parser(text)
    for token in ('a', '(', 'n', ')', '='):
        parser.take(token)
    expression_start = parser.tokens[parser.position].start
    tree = parser.expression()
    expression_end = parser.tokens[parser.position].start
    alias = None
    lower_bound = None
    if parser.peek() != END:
        separator = parser.take()
        if separator == ',':
            if parser.peek().casefold() == 'where':
                parser.take()
        elif separator.casefold() not in ('where', 'for'):
            raise Rejected('unexpected declaration suffix')
        domain_pending = separator.casefold() == 'for' or parser.peek().casefold() == 'n'
        if not domain_pending:
            name = parser.take()
            if not name.isidentifier() or name.casefold() in RESERVED:
                raise Rejected('reserved or malformed alias name')
            parser.take('=')
            alias_tree = parser.expression()
            if any(node[0] in ('n', 'symbol') for node in walk(alias_tree)):
                raise Rejected('alias must be closed and constant')
            if not any(node == ['symbol', name] for node in walk(tree)):
                raise Rejected('unused alias')
            alias = dict(name=name, ast=alias_tree)
            def expand(node):
                if node == ['symbol', name]:
                    return alias_tree
                return [expand(c) if isinstance(c, list) else c for c in node]
            tree = expand(tree)
            if parser.peek() != END:
                parser.take(',')
                domain_pending = True
        if domain_pending:
            parser.take('n')
            comparison = parser.take()
            if comparison not in ('>', '>='):
                raise Rejected('unsupported domain comparison')
            sign = -1 if parser.peek() == '-' else 1
            if sign < 0:
                parser.take()
            integer = parser.take()
            if not integer.isascii() or not integer.isdecimal():
                raise Rejected('integer domain bound required')
            lower_bound = sign * int(integer) + (comparison == '>')
            if lower_bound > offset:
                raise Rejected('source starts after archived offset')
    if parser.peek() != END:
        raise Rejected('unconsumed source suffix')
    if any(node[0] == 'symbol' for node in walk(tree)):
        raise Rejected('unbound source symbol')
    return dict(ast=tree, alias=alias, source_lower_bound=lower_bound,
                math_text=text, attribution=attribution,
                expression_span=[expression_start, expression_end],
                tokens=[dict(text=t.text, start=t.start, end=t.end) for t in parser.tokens[:-1]])
