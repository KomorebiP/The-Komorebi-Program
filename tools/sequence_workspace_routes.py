"""Retained interactive URLs enter the single maintained workspace. Komorebi P."""
import hashlib
import html
import re
from urllib.parse import urlsplit, urlunsplit, parse_qsl, urlencode

ROUTES = {
    'sequence-workspace.html': ('research-notebooks', 'Research notebooks'),
    'sequence-compare.html': ('comparison', 'Compare sequences'),
    'sequence-transfers.html': ('transfers', 'Finite-window transfers'),
    'sequence-research.html': ('research-families', 'Research families'),
    'sequence-connections.html': ('research-graph', 'Connection graph'),
    'sequence-identify.html': ('identify', 'Identify terms'),
    'sequence-modular.html': ('modular-dynamics', 'Recurrence dynamics'),
    'sequence-oeis.html': ('oeis', 'OEIS reference'),
    'sequence-network.html': ('sequence-network', 'Formula connections'),
}
ALIASES = {
    'sequence-workspace.html': ['library-search','comparison','transfers','generalized','family-explorer','research-families','research-graph','identify','modular-dynamics','oeis'],
    'sequence-research.html': ['generalized','family-explorer','research-graph','identify','modular-dynamics','research-notebooks'],
    'sequence-transfers.html': ['tr-matrices','tr-convolution-witness','tr-compose'],
}


def workspace_link(href):
    parts = urlsplit(html.unescape(href))
    if parts.scheme or parts.netloc or parts.path not in ROUTES:
        return href
    anchor = parts.fragment or ROUTES[parts.path][0]
    query = parts.query
    if parts.path == 'sequence-network.html':
        query = urlencode([('network' if k == 'q' else k, v) for k, v in parse_qsl(query, keep_blank_values=True)])
    return html.escape(urlunsplit(('', '', '' if not query else 'sequence-library.html', query, anchor)), quote=True)


def integrate_links(body):
    return re.sub(r'(?<=href=")[^"]+(?=")', lambda m: workspace_link(m[0]), body)


def build_routes(site, wrap):
    asset = 'assets/sequence-route-compat.mjs'
    site.write(asset, (site.root/'website'/asset).read_text(encoding='utf-8'))
    version = hashlib.sha256((site.output/asset).read_bytes()).hexdigest()[:12]
    for route, (anchor, title) in ROUTES.items():
        target = 'sequence-library.html#' + anchor
        aliases=''.join('<span id="'+name+'"></span>' for name in ALIASES.get(route,[]) if name!=anchor)
        body = ('<section id="'+anchor+'" data-sequence-route="'+route+'">'+aliases+'<h1>'+title+'</h1>'
                '<p>This tool is part of the Sequence Library workspace.</p>'
                '<p><a id="sequence-route-target" href="'+target+'">Open '+title.lower()+'</a></p>'
                '<noscript><p>The workspace includes readable definitions, source links and downloads without JavaScript.</p></noscript>'
                '</section><script type="module" src="'+asset+'?v='+version+'"></script>')
        site.page(route, 'Sequence Library · '+title, body)
