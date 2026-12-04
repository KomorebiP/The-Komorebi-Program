"""Check retained sequence navigation and published research. Komorebi P."""
from html.parser import HTMLParser
from urllib.parse import urlencode
import argparse,json,os,time,urllib.request

EXPECTED={
 'collection/DIRECTIONAL_GHOSTS.html':('Directional ghosts','Frobenius','2026-11-23','A small reconstruction example','Notation for implementation','Alternative minimal rescue coordinates','mathjax/tex-svg-full.js'),
 'sequence-network.html':('sequence-route-target','sequence-library.html#sequence-network','sequence-route-compat.mjs'),
 'sequence-library.html':('collection/DIRECTIONAL_GHOSTS.html','Precision-aware transfer research'),
 'assets/sequence-network-ui.mjs':('data.edges.length','focusAdded','sn-specialized-gauge','Gauge parameters and normalization','sequence-network-format.mjs'),
 'assets/sequence-network-format.mjs':('formatNetworkMath','algebraLatex','specializedGauge','gaugeFraction'),
 'assets/sequence-network.css':('.sn-fields','.sn-more-wrap','.sn-gauge-normalization'),
 'assets/reader.js':('span.arithmatex, div.arithmatex','Display equation. Scroll horizontally if needed.'),
 'assets/reader.css':('div.arithmatex.math-overflow:focus-visible',),
}

class Markup(HTMLParser):
 def __init__(self,text):super().__init__();self.ids=set();self.links=[];self.route=None;self.feed(text)
 def handle_starttag(self,tag,attrs):
  p=dict(attrs)
  if p.get('id'):self.ids.add(p['id'])
  if tag=='a' and p.get('href'):
   self.links.append(p['href'])
   if p.get('id')=='sequence-route-target':self.route=p['href']

def validate_pages(pages,revision):
 errors=[]
 for path,terms in EXPECTED.items():
  text=pages.get(path,'');missing=[s for s in terms if s.lower() not in text.lower()]
  if missing:errors.append(f'{path}: missing expected text {missing!r}')
 route=Markup(pages.get('sequence-network.html',''));reader=Markup(pages.get('sequence-library.html',''))
 if route.route!='sequence-library.html#sequence-network':errors.append('The retained network route must link to its unified reader target.')
 if 'sequence-network' not in reader.ids:errors.append('The unified reader network target anchor is missing.')
 if 'collection/DIRECTIONAL_GHOSTS.html' not in reader.links:errors.append('The unified reader research link is missing.')
 for key in ['build-info.json','build-info-after.json']:
  try:observed=json.loads(pages.get(key,''))['collection_revision']
  except (ValueError,KeyError,TypeError):errors.append(key+': invalid revision marker');continue
  if observed!=revision:errors.append(key+': deployed revision does not match '+revision)
 if pages.get('build-info.json')!=pages.get('build-info-after.json'):errors.append('Published revision metadata changed during verification.')
 return errors

def fetch_pages(base):
 pages={}
 for name in ['build-info.json',*EXPECTED,'build-info-after.json']:
  path='build-info.json' if name=='build-info-after.json' else name
  request=urllib.request.Request(base.rstrip('/')+'/'+path+'?'+urlencode({'check':'sequence-research-'+str(time.time_ns())}),headers={'User-Agent':'Komorebi-publication-check/2.0','Cache-Control':'no-cache'})
  with urllib.request.urlopen(request,timeout=18) as response:
   raw=response.read(5_000_001)
   if response.status!=200 or len(raw)>5_000_000:raise ValueError(path+': unavailable or oversized response')
   pages[name]=raw.decode('utf-8')
 return pages

def main():
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--base-url',required=True);parser.add_argument('--revision',required=True);parser.add_argument('--attempts',type=int,default=18);parser.add_argument('--output');args=parser.parse_args()
 if not 1<=args.attempts<=18:parser.error('Use 1..18 attempts.')
 errors=[]
 for attempt in range(1,args.attempts+1):
  try:errors=validate_pages(fetch_pages(args.base_url),args.revision)
  except (OSError,ValueError,UnicodeError) as error:errors=[str(error)]
  if not errors:
   result=dict(record_id='SFA-20:sequence-research-publication',status='PASS',revision=args.revision,resources=8,revision_markers=2,checks='Retained no-JavaScript route, canonical target anchor, research link/content, all original research and responsive-asset assertions, and stable deployed revision.')
   text=json.dumps(result,indent=2)+'\n';print(text)
   if args.output:
    from pathlib import Path
    Path(args.output).write_text(text,encoding='utf-8')
   if os.environ.get('GITHUB_STEP_SUMMARY'):
    with open(os.environ['GITHUB_STEP_SUMMARY'],'a',encoding='utf-8') as f:f.write('## Live sequence research verified\n\n'+text)
   return
  print(f'Attempt {attempt}/{args.attempts}: {errors}',flush=True)
  if attempt<args.attempts:time.sleep(15)
 raise SystemExit('Live sequence research NOT verified: '+'; '.join(errors))

if __name__=='__main__':main()
