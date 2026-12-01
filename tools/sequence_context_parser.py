"""Bounded contextual source expression grammar, derived from KPA-01. Author: Komorebi P.

The expression scanner and precedence retain the KPA-01 grammar. New local
alias and domain handling is defined below; this is not an independent reimplementation of KPA-01.
The language and precedence are specified in PROOFS.md. Spans count Unicode
characters; OEIS sequence offsets are separate integer fields.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import comb,factorial,isqrt
import re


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
    """Character scanner derived from the frozen KPA-01 checker scanner."""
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
        elif c in '+-*/%^(),!=>;:':
            i += 1
        else:
            raise Rejected('unsupported character at ' + str(i))
        result.append(Token(text[start:i], start, i))
        if len(result) > 512:
            raise Rejected('token cap')
    result.append(Token(END, len(text), len(text)))
    return result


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
            if op in ('*', '/', '%') or op.casefold()=='mod':
                self.take()
                tree = [{'*': 'mul', '/': 'div', '%': 'mod', 'mod':'mod'}[op.casefold()], tree, self.unary()]
            elif op == '(' or op[:1] in '0123456789' or (op != END and op.casefold() not in ('where', 'for', 'and', 'if', 'or') and (op[0].isalpha() or op[0] == '_')):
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


PROFILE='SFA-08:scalar-context-v1'
ALIAS_RESERVED=set(FUNCTIONS)|{'n','a','where','for','and','if','or','mod','start','end'}
TERMINAL_CITATION=re.compile(r'\s+-\s+_[^_\n]+_,\s+[A-Z][a-z]{2}\s+\d{1,2}\s+\d{4}[.;]?\s*$')


def symbols(tree):
    return {t[1] for t in walk(tree) if t[0]=='symbol'}


def expand_aliases(tree,definitions):
    """Capture-free substitution in a binder-free grammar, with a size check first."""
    used=set();sizes={}
    def size(t,active=()):
        if t[0]=='symbol':
            name=t[1]
            if name not in definitions:raise Rejected('undefined scalar symbol: '+name)
            if name in active:raise Rejected('cyclic scalar aliases')
            used.add(name)
            if name not in sizes:sizes[name]=size(definitions[name],active+(name,))
            return sizes[name]
        total=1
        for child in t[1:]:
            if isinstance(child,list):total+=size(child,active)
            if total>2048:raise Rejected('expanded tree size cap')
        return total
    if size(tree)>2048:raise Rejected('expanded tree size cap')
    if used!=set(definitions):raise Rejected('unused scalar declaration')
    def replace(t):
        if t[0]=='symbol':return replace(definitions[t[1]])
        return [replace(x) if isinstance(x,list) else x for x in t]
    return replace(tree)


def parse_context(body,offset):
    if not isinstance(body,str) or len(body)>4096 or uncertain(body):raise Rejected('source type, size or uncertainty')
    if type(offset) is not int or len(str(offset))>32:raise Rejected('exact bounded offset metadata required')
    citation=TERMINAL_CITATION.search(body);attribution=citation[0].strip() if citation else ''
    text=(body[:citation.start()] if citation else body).strip()
    if text.endswith('.'):text=text[:-1].rstrip()
    p=Parser(text);bound=None;prefix=False;aliases=[];where=False
    def index_bound():
        nonlocal bound
        if bound is not None:raise Rejected('repeated index condition')
        if p.take('n')!='n':raise Rejected('only lower-case index n is supported')
        op=p.take()
        if op not in ('>=','>'):raise Rejected('only literal lower index bounds are supported')
        sign=-1 if p.peek()=='-' else 1
        if p.peek() in ('-','+'):p.take()
        value=p.take()
        if not re.fullmatch(r'0|[1-9]\d*',value) or len(value)>32:raise Rejected('literal index bound required')
        number=sign*int(value);bound=dict(operator=op,literal=str(number),lower=str(number+(op=='>')))
    if p.peek().casefold()=='for':
        p.take();index_bound();prefix=True
        if p.take() not in (',',':'):raise Rejected('prefix condition delimiter required')
    for token in ('a','(','n',')','='):
        value=p.take(token)
        if token=='n' and value!='n':raise Rejected('only lower-case index n is supported')
    start=p.tokens[p.position].start;tree=p.expression();end=p.tokens[p.position].start
    while p.peek()!=END:
        separated=False
        if p.peek() in (',',';') or p.peek().casefold()=='and':p.take();separated=True
        if p.peek()==END:raise Rejected('trailing declaration separator')
        word=p.peek().casefold()
        if word=='where':
            if where:raise Rejected('repeated where clause')
            p.take();where=True
        elif word=='for':p.take();index_bound();continue
        elif not separated:raise Rejected('declaration separator required')
        if p.peek()=='n' and p.tokens[p.position+1].text in ('>=','>'):
            index_bound();continue
        if not where:raise Rejected('local definitions require where')
        name=p.take()
        if not re.fullmatch('[A-Za-z][A-Za-z0-9_]{0,31}',name) or name.casefold() in ALIAS_RESERVED:raise Rejected('reserved or unsupported alias name')
        if name in {a['name'] for a in aliases}:raise Rejected('repeated scalar declaration')
        if len(aliases)>=8:raise Rejected('alias count cap')
        p.take('=');a_start=p.tokens[p.position].start;alias_tree=p.expression();a_end=p.tokens[p.position].start
        aliases.append(dict(name=name,ast=alias_tree,source=text[a_start:a_end].strip(),span=[a_start,a_end],dependencies=sorted(symbols(alias_tree))))
    if not aliases and bound is None:raise Rejected('not a contextual declaration')
    expanded=expand_aliases(tree,{a['name']:a['ast'] for a in aliases})
    first=max(offset,int(bound['lower'])) if bound else offset
    return dict(profile=PROFILE,math_source=text,attribution=attribution,expression_source=text[start:end].strip(),expression_span=[start,end],expression_ast=tree,aliases=aliases,expanded_ast=expanded,domain=dict(archived_offset=str(offset),condition=bound,first_index=str(first),tail_only=first>offset,prefix_condition=prefix))


class UnsupportedEvaluation(ValueError):pass


def evaluate_tree(tree,n,definitions=None):
    """Exact rational finite evaluator. Unsupported roots are never approximated."""
    if type(n) is not int or abs(n)>4096:raise UnsupportedEvaluation('index resource cap')
    definitions=definitions or {};cache={};active=set();visits=0
    def bounded(value):
        value=Fraction(value)
        if max(abs(value.numerator).bit_length(),value.denominator.bit_length())>8192:raise UnsupportedEvaluation('integer size cap')
        return value
    def integer(value):
        if value.denominator!=1:raise UnsupportedEvaluation('integer argument required')
        return value.numerator
    def ev(t,depth=0):
        nonlocal visits
        visits+=1
        if visits>4096 or depth>256:raise UnsupportedEvaluation('evaluation resource cap')
        op=t[0]
        if op=='const':return bounded(Fraction(t[1],t[2]))
        if op=='n':return Fraction(n)
        if op=='symbol':
            name=t[1]
            if name in active or name not in definitions:raise UnsupportedEvaluation('undefined or cyclic alias')
            if name not in cache:
                active.add(name);cache[name]=ev(definitions[name],depth+1);active.remove(name)
            return cache[name]
        if op=='neg':return -ev(t[1],depth+1)
        if op=='call':
            args=[ev(x,depth+1) for x in t[2:]];fn=t[1]
            if fn=='floor':return Fraction(args[0].numerator//args[0].denominator)
            if fn=='ceil':return Fraction(-((-args[0].numerator)//args[0].denominator))
            if fn=='sqrt':
                value=args[0]
                if value<0:raise UnsupportedEvaluation('square root outside real domain')
                a,b=isqrt(value.numerator),isqrt(value.denominator)
                if a*a!=value.numerator or b*b!=value.denominator:raise UnsupportedEvaluation('nonrational square root')
                return Fraction(a,b)
            if fn=='factorial':
                k=integer(args[0])
                if not 0<=k<=256:raise UnsupportedEvaluation('factorial resource/domain cap')
                return bounded(factorial(k))
            if fn=='binomial':
                a,b=map(integer,args)
                if not 0<=a<=4096:raise UnsupportedEvaluation('binomial resource/domain cap')
                return bounded(comb(a,b) if 0<=b<=a else 0)
            if fn=='fib':
                k=integer(args[0])
                if not 0<=k<=4096:raise UnsupportedEvaluation('Fibonacci resource/domain cap')
                a,b=0,1
                for _ in range(k):a,b=b,a+b
                return bounded(a)
            raise UnsupportedEvaluation('unsupported function')
        a=ev(t[1],depth+1);b=ev(t[2],depth+1)
        if op=='add':return bounded(a+b)
        if op=='sub':return bounded(a-b)
        if op=='mul':return bounded(a*b)
        if op=='div':
            if not b:raise UnsupportedEvaluation('zero denominator')
            return bounded(a/b)
        if op=='mod':
            x,y=integer(a),integer(b)
            if y<=0:raise UnsupportedEvaluation('positive modulus required')
            return Fraction(x%y)
        if op=='pow':
            k=integer(b)
            if abs(k)>4096 or max(abs(a.numerator).bit_length(),a.denominator.bit_length())*abs(k)>8192:raise UnsupportedEvaluation('power resource cap')
            if not a and k<0:raise UnsupportedEvaluation('zero negative power')
            return bounded(a**k)
        raise UnsupportedEvaluation('unsupported tree operation')
    return ev(tree)



