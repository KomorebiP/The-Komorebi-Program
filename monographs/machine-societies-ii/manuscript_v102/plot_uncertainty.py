#!/usr/bin/env python3
"""Author: Komorebi P. Draw the exact validation-risk comparisons."""
from pathlib import Path
from fractions import Fraction
import hashlib
import json
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent / "manuscript_v05/evidence/run_01/uncertainty_results.json"
OUT = ROOT / "figures"


def main():
    data = json.loads(DATA.read_text())
    rows = [r for r in data["cases"] if r["H"] == 12 and r["B"] == 4]
    if {r["scheme"] for r in rows} != {"bounty", "capped"}:
        raise ValueError("The named threshold illustration is missing.")
    for row in rows:
        slope = 6 if row["scheme"] == "bounty" else 4
        for item in row["theta_results"]:
            theta = Fraction(item["theta"])
            expected = 10 + slope * theta
            if Fraction(item["committed_max_Q"]) != expected:
                raise ValueError("Plotted committed formula differs from recorded evidence.")
            if Fraction(item["optional_max_Q"]) != max(12, expected):
                raise ValueError("Plotted threshold differs from recorded optional optimum.")
    OUT.mkdir(exist_ok=True)
    ink, teal, ochre, gray = "#382D40", "#795672", "#927040", "#827D86"
    plt.rcParams.update({
        "font.family": "Liberation Sans", "font.size": 10.8,
        "axes.titlesize": 12.2, "axes.titleweight": "bold",
        "axes.labelsize": 11.8, "xtick.labelsize": 10.5,
        "ytick.labelsize": 10.5, "axes.spines.top": False,
        "axes.spines.right": False, "axes.edgecolor": "#A39AA7",
        "axes.labelcolor": ink, "text.color": ink,
        "xtick.color": "#716C75", "ytick.color": "#716C75",
        "pdf.fonttype": 42, "mathtext.fontset": "stix",
    })
    fig, axes = plt.subplots(1, 2, figsize=(8.2, 4.0), layout="constrained")
    ax = axes[0]
    theta = [i / 100 for i in range(101)]
    ax.plot(theta, [10 + 6*x for x in theta], color=teal, lw=2.25,
            label="Installation bounty")
    ax.plot(theta, [10 + 4*x for x in theta], color=ochre, lw=2.25,
            label="Capped use reward")
    ax.axhline(12, color=gray, lw=1.55, linestyle=(0, (4, 3)),
               label="No project")
    ax.vlines([1/3, 1/2], 9.7, 12, colors=[teal, ochre],
              linestyles=(0, (2, 3)), linewidth=1)
    ax.scatter([1/3, 1/2], [12, 12], s=34,
               c=[teal, ochre], edgecolors="white", linewidths=.8, zorder=5)
    ax.annotate(r"$\theta=1/3$", xy=(1/3, 12), xytext=(.14, 13.35),
                color=teal, fontsize=11,
                arrowprops={"arrowstyle": "-", "color": teal, "lw": .9})
    ax.annotate(r"$\theta=1/2$", xy=(1/2, 12), xytext=(.68, 10.7),
                color=ochre, fontsize=11,
                arrowprops={"arrowstyle": "-", "color": ochre, "lw": .9})
    ax.set(xlim=(-.025, 1.025), ylim=(9.7, 16.45),
           xticks=[0, .25, .5, .75, 1], yticks=[10, 12, 14, 16],
           xlabel=r"Validation success probability $\theta$",
           ylabel="Expected ordinary service")
    ax.set_title("A   Risk and reward timing", loc="left", pad=12)
    ax.text(.99, .02, "H = 12  ·  B = 4", transform=ax.transAxes,
            ha="right", va="bottom", fontsize=9.6, color="#716C75")
    ax.legend(frameon=False, fontsize=10.1, loc="upper left", handlelength=2.3)
    ax.grid(axis="y", color="#E8E2E9", lw=.6, zorder=0)

    ax = axes[1]
    hb = list(range(8, 17)); hc = list(range(10, 17))
    tb = [Fraction(2, h-6) for h in hb]
    tc = [Fraction(2, h-8) for h in hc]
    ax.plot(hb, [float(x) for x in tb], color=teal, lw=2.05,
            marker="o", markersize=4.2, label="Installation bounty")
    ax.plot(hc, [float(x) for x in tc], color=ochre, lw=2.05,
            marker="D", markersize=4.1, label="Capped use reward")
    ax.set(xlim=(7.7, 16.3), ylim=(.10, 1.08),
           xticks=list(range(8, 17, 2)), yticks=[.25, .5, .75, 1],
           xlabel="Evaluation horizon H",
           ylabel="Success probability at a tie")
    ax.set_title("B   Horizon and success threshold", loc="left", pad=12)
    ax.text(.98, .94, "Above a boundary:\nstrict ordinary-service gain",
            transform=ax.transAxes, ha="right", va="top",
            fontsize=10.0, color=ink, linespacing=1.35)
    ax.text(.98, .03, "B = 4", transform=ax.transAxes,
            ha="right", va="bottom", fontsize=9.6, color="#716C75")
    ax.legend(frameon=False, fontsize=10.1, loc="lower left", handlelength=2.3)
    ax.grid(axis="y", color="#E8E2E9", lw=.6, zorder=0)

    fig.savefig(OUT / "uncertainty_frontiers.pdf", metadata={
        "Author": "Komorebi P.",
        "Title": "Validation risk and contingent compensation",
        "Subject": "Exact model formulas; no empirical observations",
    })
    fig.savefig(OUT / "uncertainty_frontiers.png", dpi=220)
    plt.close(fig)
    (OUT / "UNCERTAINTY_FIGURE_PROVENANCE.json").write_text(json.dumps({
        "author": "Komorebi P.",
        "kind": "Exact conditional model figure, not empirical data",
        "proof_source": "chapters/10_uncertainty_proofs.tex",
        "evidence_source": "../manuscript_v05/evidence/run_01/uncertainty_results.json",
        "evidence_sha256": hashlib.sha256(DATA.read_bytes()).hexdigest(),
        "left": "H=12,B=4; committed maxima 10+6theta and 10+4theta; no-project12.",
        "right": "B4 equality thresholds 2/(H-6) and 2/(H-8), displayed only in [0,1].",
        "right_bounty_points": [[h, str(t)] for h,t in zip(hb,tb)],
        "right_capped_points": [[h, str(t)] for h,t in zip(hc,tc)],
        "interpretation": "Strict preference is above a threshold; equality is a tie. H is integer.",
        "alignment": "All seven recorded probabilities at H12,B4 match both plotted maxima and the optional envelope.",
        "rendering": "Float coordinates draw the figure; exact fractions above identify threshold values.",
    }, indent=2) + "\n")
    print("Created exact risk-comparison vector PDF and PNG.")


if __name__ == "__main__":
    main()
