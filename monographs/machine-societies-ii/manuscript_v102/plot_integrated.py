#!/usr/bin/env python3
"""Author: Komorebi P. Reproduce exact figures for the coupled labor model."""
from pathlib import Path
import json
import math
import hashlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent / "manuscript_v04" / "evidence" / "integrated_results.json"
OUT = ROOT / "figures"

def bounty_max(h, b):
    if h < 3 or b > 3*h-7:
        return None
    return min(2*h-6, (2*(3*h-7-b))//3)

def capped_max(h, b):
    return 2*h-6-b if h >= b+3 else None

def main():
    data = json.loads(DATA.read_text())
    OUT.mkdir(exist_ok=True)
    # Read-only alignment of plotted formulas with the delivered finite evidence.
    for scheme, formula in (("bounty", bounty_max), ("capped", capped_max)):
        for row in data[scheme]:
            if not row["mandatory"] and row["B"] == 4:
                if formula(row["H"], 4) != row["installed_max"]:
                    raise ValueError("Figure formula does not match the pinned evidence.")
    plt.rcParams.update({
        "font.family": "Liberation Sans", "font.size": 11.8,
        "axes.titlesize": 12.2, "axes.labelsize": 11.8,
        "xtick.labelsize": 10.5, "ytick.labelsize": 10.5,
        "mathtext.fontset": "stix", "axes.spines.top": False,
        "axes.spines.right": False, "axes.edgecolor": "#827D86",
        "axes.labelcolor": "#382D40", "text.color": "#382D40",
        "xtick.color": "#716C75", "ytick.color": "#716C75",
        "pdf.fonttype": 42, "ps.fonttype": 42,
    })
    ink, teal, ochre, gray = "#382D40", "#795672", "#927040", "#827D86"
    fig, axes = plt.subplots(1, 2, figsize=(8.0, 4.15), layout="constrained")
    ax = axes[0]
    pairs = [(p, q) for p in range(15) for q in range(9)
             if q <= 8 and p+q+math.ceil(q/2) <= 14]
    ax.scatter([p for p,q in pairs], [q for p,q in pairs],
               s=14, color="#CEC1D0", zorder=2, linewidths=0)
    ps=list(range(15)); qs=[bounty_max(7,p) for p in ps]
    ax.plot(ps, qs, color=ink, linewidth=1.7, marker=".", markersize=4, zorder=3)
    ax.scatter([4],[6],s=60,color=teal,zorder=5,edgecolors="white",linewidths=.7)
    ax.scatter([4],[4],s=60,color=ochre,zorder=5,edgecolors="white",linewidths=.7,marker="D")
    ax.annotate("Bounty: Q = 6", xy=(4,6),xytext=(6.1,7.0),
                arrowprops={"arrowstyle":"-", "color":teal,"lw":.8},
                color=teal,fontsize=9.7)
    ax.annotate("Capped use: Q = 4", xy=(4,4),xytext=(7.0,5.1),
                arrowprops={"arrowstyle":"-", "color":ochre,"lw":.8},
                color=ochre,fontsize=9.7)
    ax.axvline(4,color="#E1DAE4",lw=.8,zorder=1)
    ax.set(xlim=(-.4,14.4),ylim=(-.35,9),xticks=range(0,15,2),
           yticks=range(0,9,2),xlabel="Delivered compensation P",
           ylabel="Ordinary service Q")
    ax.set_title("(a) Installed frontier, H = 7",loc="left",pad=11)
    ax.grid(axis="y",color="#E8E2E9",linewidth=.55,zorder=0)
    ax=axes[1]
    hs=list(range(3,13))
    ax.plot(hs,hs,color=gray,ls=(0,(4,3)),lw=1.4,label="No installation (P = 0)")
    hb=[h for h in hs if bounty_max(h,4) is not None]
    hc=[h for h in hs if capped_max(h,4) is not None]
    ax.plot(hb,[bounty_max(h,4) for h in hb],color=teal,lw=1.8,
            marker="o",markersize=3.5,label="Fixed bounty, B = 4")
    ax.plot(hc,[capped_max(h,4) for h in hc],color=ochre,lw=1.8,
            marker="D",markersize=3.5,label="Exhausted cap, B = 4")
    ax.set(xlim=(2.7,12.3),ylim=(-.6,17.5),xticks=range(3,13),
           yticks=range(0,18,4),xlabel="Evaluation horizon H",
           ylabel="Maximum ordinary service Q")
    ax.set_title("(b) Horizon and payment timing",loc="left",pad=11)
    ax.grid(axis="y",color="#E8E2E9",linewidth=.55,zorder=0)
    ax.legend(frameon=False,fontsize=10.1,loc="upper left",handlelength=2.3)
    fig.savefig(OUT/"integrated_frontiers.pdf",
                metadata={"Author":"Komorebi P.","Title":"Exact integrated labor frontiers"})
    fig.savefig(OUT/"integrated_frontiers.png",dpi=190)
    plt.close(fig)
    (OUT/"FIGURE_PROVENANCE.json").write_text(json.dumps({
        "author":"Komorebi P.",
        "kind":"Exact conditional mathematical figure, not empirical data",
        "design_revision":"v1.0.1: established monograph palette and Liberation Sans navigation; exact values unchanged.",
        "source":"chapters/08_integrated_proofs.tex",
        "evidence":"../manuscript_v04/evidence/integrated_results.json",
        "evidence_sha256":hashlib.sha256(DATA.read_bytes()).hexdigest(),
        "left":"All integer pairs from the proved H=7 bounty inequalities, P0..14.",
        "right":"Proved fixed-bounty and exhausted-cap formulas at B4,H3..12; infeasible branches omitted.",
        "alignment":"Plotted B4 formulas agree with every applicable row in the frozen exact evidence."
    },indent=2)+"\n")
    print("Created vector PDF and PNG of exact integrated frontiers.")

if __name__ == "__main__":
    main()
