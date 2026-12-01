#!/usr/bin/env python3
"""Draw a fixed exact example; floating point is used only for placement."""
from pathlib import Path
from fractions import Fraction
import hashlib
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent / 'manuscript_v10/evidence/reproduction_time_run_02/results.json'
EXPECTED = '4b38e4ab92ce6359a080d36aefe72f29f7fe0fe8a9750a4eaa5dc2b8e3182dba'
INK, TEAL, OCHRE, GRAY = '#382D40', '#795672', '#927040', '#827D86'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    if sha(DATA) != EXPECTED:
        raise ValueError('Frozen reproduction evidence changed.')
    data = json.loads(DATA.read_text())
    row = [r for r in data['population']['records'] if r[:4] == [20,4,1,1]]
    assert row == [[20,4,1,1,5,3,[3],12]]
    ns = list(range(6))
    upkeep = [n+n*(n-1)//2 for n in ns]
    processing = [4*n for n in ns]
    remaining = [20-m for m in upkeep]
    # Inspect the actual service catalogue at each displayed integer population.
    service = [max(q for q in range(21) if q<=4*n and q+m<=20)
               for n,m in zip(ns,upkeep)]
    assert service == [min(p,r) for p,r in zip(processing,remaining)]
    assert service == [0,4,8,12,10,5]
    ex = data['copy']['named_example']
    horizons = [r['H'] for r in ex]
    gains = [Fraction(r['gain']) for r in ex]
    assert horizons == [1,2,3,4]
    assert gains == [Fraction(-3),Fraction(-1),Fraction(0),Fraction(1,2)]
    assert gains == [-3+4*sum((Fraction(1,2)**t for t in range(1,H)),Fraction(0)) for H in horizons]
    plt.rcParams.update({'font.family':'Liberation Sans','font.size':11,'axes.titlesize':12,
                         'axes.titleweight':'bold','axes.spines.top':False,
                         'axes.spines.right':False,'text.color':INK,
                         'axes.labelcolor':INK,'xtick.color':GRAY,'ytick.color':GRAY,
                         'pdf.fonttype':42,'mathtext.fontset':'stix'})
    fig,axes=plt.subplots(1,2,figsize=(8.4,4.85))
    fig.subplots_adjust(left=.08,right=.98,bottom=.24,top=.78,wspace=.37)
    fig.text(.5,.97,'Productive copying has two different limits',ha='center',va='top',
             fontsize=14,fontweight='bold')
    fig.text(.5,.90,r'$R=20,\ a=4,\ m=1,\ \gamma=1$',ha='center',color=GRAY,fontsize=12)
    ax=axes[0]
    ax.plot(ns,processing,color=GRAY,ls=(0,(4,3)),lw=1.5,label='Processing limit')
    ax.plot(ns,remaining,color=OCHRE,ls=(0,(2,2)),lw=1.7,label='Resource limit')
    ax.plot(ns,service,color=TEAL,lw=2.2,marker='o',ms=5.6,label='Feasible service')
    ax.scatter([3],[12],s=85,facecolor='white',edgecolor=TEAL,lw=2,zorder=4)
    ax.annotate('3 agents; 12 services',(3,12),xytext=(.6,15.8),fontsize=10.7,
                arrowprops={'arrowstyle':'-','color':TEAL,'lw':1},color=TEAL,
                bbox={'facecolor':'white','edgecolor':'none','pad':2})
    ax.set(xlabel='Active population',ylabel='Services per period',xticks=ns,ylim=(-.5,22))
    ax.set_title('A   A resource bottleneck',loc='left',pad=12)
    ax.grid(axis='y',color='#E8E2E9',lw=.7);ax.set_axisbelow(True)
    ax.legend(loc='lower left',bbox_to_anchor=(-.14,-.40),frameon=False,fontsize=10.3,ncol=1)
    ax=axes[1]
    ax.axhline(0,color=GRAY,lw=1.1)
    ax.plot(horizons,[float(g) for g in gains],color=TEAL,lw=2.2,marker='o',ms=6)
    for H,g in zip(horizons,gains):
        ax.annotate(str(g),(H,float(g)),xytext=(0,10),textcoords='offset points',
                    ha='center',fontsize=11.5,color=TEAL)
    ax.set(xlabel='Measured horizon',ylabel='Gain from one copy',xticks=horizons,
           ylim=(-3.5,1.1),xlim=(.75,4.25))
    ax.set_title('B   A timing threshold',loc='left',pad=12)
    ax.grid(axis='y',color='#E8E2E9',lw=.7);ax.set_axisbelow(True)
    ax.text(.5,-.26,'Two agents initially; startup cost 12\nDiscount 1/2; terminal value zero',
            transform=ax.transAxes,ha='center',va='top',fontsize=10.8,color=GRAY)
    out=ROOT/'figures';out.mkdir(exist_ok=True)
    pdf=out/'productive_reproduction.pdf';png=out/'productive_reproduction.png'
    fig.savefig(pdf,metadata={'Author':'Komorebi P.','Title':'Productive reproduction',
                             'CreationDate':None,'ModDate':None})
    fig.savefig(png,dpi=220)
    plt.close(fig)
    provenance={'kind':'Exact conditional model illustration; no empirical observations',
                'evidence_source':'../manuscript_v10/evidence/reproduction_time_run_02/results.json',
                'evidence_sha256':sha(DATA),'script_source':'plot_reproduction.py',
                'script_sha256':sha(Path(__file__)),
                'population':{'n':ns,'upkeep':upkeep,'processing':processing,'resource_remaining':remaining,'service':service},
                'copy':{'H':horizons,'gain':[str(g) for g in gains]},
                'validation':'Named marginal gains and population maximum agree with frozen exact evidence. The six displayed service maxima were independently reconstructed from the explicit integer action catalogue; no expanded parameter sweep.',
                'interpretation':'Integer populations and horizons. Lines guide the eye. Initial resource ceiling repeats each period; no storage, population rights, welfare, or empirical optimality is inferred.',
                'artifacts':{'pdf_sha256':sha(pdf),'png_sha256':sha(png)}}
    (out/'REPRODUCTION_FIGURE_PROVENANCE.json').write_text(json.dumps(provenance,indent=2)+'\n')
    print('Created vector PDF and PNG with exact-data provenance.')

if __name__=='__main__':
    main()
