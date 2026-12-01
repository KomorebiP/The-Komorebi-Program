#!/usr/bin/env python3
"""Author: Komorebi P. Draw the checked sequential-discovery illustration.

The plotted values are exact model outputs. Source evidence is immutable.
Matplotlib uses floats only to place the exact, independently checked values.
"""
from pathlib import Path
from fractions import Fraction
import hashlib
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent / 'manuscript_v06/evidence/run_01/sequential_results.json'
OUT = ROOT / 'figures'
SOURCE_SHA = 'c31322a61700d39e45521bcae3dc20e15556727c04c74cb7f655e78e790630f2'
INK, TEAL, OCHRE, GRAY = '#382D40', '#795672', '#927040', '#827D86'
MUTED, RULE = '#716C75', '#E8E2E9'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checked_data():
    if sha(DATA) != SOURCE_SHA:
        raise ValueError('The frozen sequential evidence identity changed.')
    data = json.loads(DATA.read_text())
    example = data['retry_option_example']
    assert (example['H'], example['B'], example['theta'], example['baseline_Q']) == (12, 4, ['1/4', '3/4'], 12)
    theta = tuple(Fraction(x) for x in example['theta'])
    weights = (theta[0], (1-theta[0])*theta[1], (1-theta[0])*(1-theta[1]))
    assert weights == (Fraction(1, 4), Fraction(9, 16), Fraction(3, 16))
    assert sum(weights) == 1
    assert 1-weights[-1] == Fraction(example['installation_probability']) == Fraction(13, 16)
    assert 4*(1-weights[-1]) == Fraction(example['expected_award']) == Fraction(13, 4)
    branch = {}
    expected = {}
    row_counts = {}
    for scheme, corner in [('bounty', (16, 12, 8)), ('cap', (14, 10, 8))]:
        matches = [r for r in data['cases'] if (r['scheme'], r['H'], r['B'], r['N']) == (scheme, 12, 4, 2)]
        assert len(matches) == 1
        case = matches[0]
        vectors = [tuple(row) for row in case['committed_branch_vectors']]
        assert vectors and all(len(row) == 3 for row in vectors)
        maxima = tuple(max(row[k] for row in vectors) for k in range(3))
        assert maxima == corner and corner in vectors
        # A common corner must actually be attainable, not only separately maximal.
        two = sum(w*q for w, q in zip(weights, corner))
        assert two == max(sum(w*q for w, q in zip(weights, row)) for row in vectors)
        probs = [item for item in case['probability_results'] if item['theta'] == ['1/4', '3/4']]
        assert len(probs) == 1
        rate = probs[0]
        assert Fraction(rate['committed_maximum']) == two
        assert Fraction(rate['committed_installation_probability']) == Fraction(13, 16)
        assert Fraction(rate['committed_expected_award']) == Fraction(13, 4)
        # K=1 is the recorded named formula illustration: success corner1,
        # failure H-2. Its provenance is distinguished from the full K=2 set.
        one = theta[0]*corner[0]+(1-theta[0])*(12-2)
        named = example['schemes'][scheme]
        assert one == Fraction(named['one_attempt'])
        assert two == Fraction(named['two_attempts'])
        assert Fraction(named['optional']) == Fraction(rate['optional_maximum'])
        expected[scheme] = (Fraction(12), one, two)
        branch[scheme] = corner
        row_counts[scheme] = len(vectors)
    assert expected['bounty'] == (Fraction(12), Fraction(23, 2), Fraction(49, 4))
    assert expected['cap'] == (Fraction(12), Fraction(11), Fraction(85, 8))
    return expected, branch, weights, row_counts


def main():
    expected, branch, weights, row_counts = checked_data()
    OUT.mkdir(exist_ok=True)
    plt.rcParams.update({
        'font.family': 'Liberation Sans', 'font.size': 10.8,
        'axes.titlesize': 12.0, 'axes.titleweight': 'bold',
        'axes.labelsize': 11.6, 'xtick.labelsize': 10.5,
        'ytick.labelsize': 10.5, 'axes.spines.top': False,
        'axes.spines.right': False, 'axes.edgecolor': '#A39AA7',
        'axes.labelcolor': INK, 'text.color': INK,
        'xtick.color': MUTED, 'ytick.color': MUTED,
        'pdf.fonttype': 42, 'mathtext.fontset': 'stix',
        'savefig.facecolor': 'white',
    })
    fig, axes = plt.subplots(1, 2, figsize=(8.4, 4.95), gridspec_kw={'width_ratios': [1, 1.06]})
    fig.subplots_adjust(left=.085, right=.985, bottom=.305, top=.80, wspace=.31)
    fig.text(.5, .98, 'Sequential discovery and a contingent award', ha='center', va='top',
             fontsize=13.0, fontweight='bold', color=INK)
    fig.text(.5, .915, r'$H=12,\ B=4,\ \theta_1=1/4;\ \theta_2=3/4$ after the first failure',
             ha='center', va='center', fontsize=11.3, color=MUTED)

    ax = axes[0]
    ax.set_axisbelow(True)
    ax.grid(axis='y', color=RULE, lw=.65)
    ax.axhline(12, color=GRAY, lw=1.45, linestyle=(0, (4, 3)), zorder=1)
    ax.plot([0, 1, 2], [float(v) for v in expected['bounty']], color=TEAL,
            lw=2.15, marker='o', markersize=5.7, markeredgecolor='white',
            markeredgewidth=.8, zorder=4)
    ax.plot([0, 1, 2], [float(v) for v in expected['cap']], color=OCHRE,
            lw=2.05, linestyle=(0, (4, 2)), marker='D', markersize=5.1,
            markeredgecolor='white', markeredgewidth=.8, zorder=3)
    labels = [(0, 12, r'$12$', INK, 9),
              (1, 11.5, r'$23/2$', TEAL, 10),
              (2, 12.25, r'$49/4$', TEAL, 10),
              (1, 11, r'$11$', OCHRE, -18),
              (2, 10.625, r'$85/8$', OCHRE, -18)]
    for x, y, label, color, dy in labels:
        ax.annotate(label, (x, y), xytext=(0, dy), textcoords='offset points',
                    ha='center', va='bottom', fontsize=11.6, color=color)
    ax.set(xlim=(-.18, 2.20), ylim=(10.12, 12.83), xticks=[0, 1, 2],
           yticks=[10.5, 11, 11.5, 12, 12.5],
           xlabel=r'Committed attempt limit $K$', ylabel='Expected ordinary service')
    ax.set_title('A   Value of preserving a retry', loc='left', pad=12)

    ax = axes[1]
    ax.set_axisbelow(True)
    ax.grid(axis='y', color=RULE, lw=.65)
    xs = [0, 1, 2]
    width = .32
    bars_b = ax.bar([x-.18 for x in xs], branch['bounty'], width=width,
                    color=TEAL, zorder=3)
    bars_c = ax.bar([x+.18 for x in xs], branch['cap'], width=width,
                    color='#E3C6AC', edgecolor=OCHRE, hatch='///', linewidth=.7, zorder=3)
    for bars in (bars_b, bars_c):
        for bar in bars:
            value = int(bar.get_height())
            ax.text(bar.get_x()+bar.get_width()/2, value+.30, str(value),
                    ha='center', va='bottom', fontsize=10.8, color=INK)
    ax.set(ylim=(0, 18.1), yticks=[0, 4, 8, 12, 16],
           xticks=xs, xticklabels=['Success at 1\n' + r'$(1/4)$',
                                 'First success at 2\n' + r'$(9/16)$',
                                 'Both fail\n' + r'$(3/16)$'],
           ylabel='Maximum ordinary service')
    ax.tick_params(axis='x', length=0, pad=7)
    ax.set_title(r'B   Branch maxima for $K=2$', loc='left', pad=12)
    ax.set_xlabel('Event (unconditional probability)', labelpad=8)

    handles = [Line2D([0], [0], color=TEAL, lw=2.15, marker='o', markersize=5,
                      label='Installation bounty'),
               Line2D([0], [0], color=OCHRE, lw=2.05, linestyle=(0, (4, 2)), marker='D',
                      markersize=4.6, label='Capped use reward'),
               Line2D([0], [0], color=GRAY, lw=1.45, linestyle=(0, (4, 3)), label='No project')]
    fig.legend(handles=handles, loc='center', bbox_to_anchor=(.5, .10),
               ncol=3, frameon=False, fontsize=10.6, handlelength=2.6, columnspacing=2.1)
    fig.text(.5, .035, r'For $K=2$: award $4$ on either success, $0$ on failure; '
             r'$\Pr(\mathrm{installation})=13/16$.',
             ha='center', va='center', fontsize=10.3, color=MUTED)
    pdf = OUT/'sequential_options.pdf'
    png = OUT/'sequential_options.png'
    fig.savefig(pdf, metadata={'Author': 'Komorebi P.',
                              'Title': 'Sequential discovery and a contingent award',
                              'Subject': 'Exact finite model outputs; no empirical observations'})
    fig.savefig(png, dpi=220)
    plt.close(fig)
    record = {
        'author': 'Komorebi P.',
        'kind': 'Exact conditional-model figure, not empirical data',
        'evidence_source': '../manuscript_v06/evidence/run_01/sequential_results.json',
        'evidence_sha256': SOURCE_SHA,
        'script_source': 'plot_sequential.py',
        'script_sha256': sha(Path(__file__).resolve()),
        'parameters': {'H': 12, 'B': 4, 'conditional_probabilities': ['1/4', '3/4']},
        'left': {'committed_attempt_limits': [0, 1, 2],
                 'bounty_Q': [str(v) for v in expected['bounty']],
                 'capped_Q': [str(v) for v in expected['cap']],
                 'no_project_Q': '12'},
        'right': {'events': ['first success at 1', 'first success at 2', 'both fail'],
                  'unconditional_probabilities': [str(v) for v in weights],
                  'bounty_maxima': list(branch['bounty']),
                  'capped_maxima': list(branch['cap']),
                  'conditional_award': ['4', '4', '0'],
                  'installation_probability': '13/16', 'expected_award': '13/4'},
        'validation': {
            'complete_K2_vector_counts': row_counts,
            'K2': 'The plotted upper corner is a recorded jointly attainable vector and attains the exact weighted maximum over every recorded vector; it agrees with recorded Bellman maxima.',
            'K1': 'Values agree with the recorded named formula illustration and with theta1 times the first-success maximum plus (1-theta1)(H-2). No separate new K1 experiment is claimed.',
            'weights': 'Recomputed exactly from the declared conditional probabilities and checked against the recorded installation probability and expected award.'},
        'interpretation': 'K = 0 is no project. Lines in panel A guide the eye between integer attempt limits. All plotted K = 1 and K = 2 values are committed maxima. Optional development can choose a different limit under each rule. The branch comparison holds the conditional award fixed, while payment timing differs. No welfare or probability-learning claim is made.',
        'rendering': 'Liberation Sans, navy/teal/ochre; vector PDF and 220 dpi PNG. Floating coordinates render exact rational values. The 8.4 by 4.95 inch source is designed for a 6.7-inch text measure. Axis titles, shared legend, and award note occupy distinct rows.',
        'artifacts': {'pdf_sha256': sha(pdf), 'png_sha256': sha(png)},
    }
    (OUT/'SEQUENTIAL_FIGURE_PROVENANCE.json').write_text(json.dumps(record, indent=2)+'\n')
    print('Created sequential_options.pdf/.png after exact evidence checks.')


if __name__ == '__main__':
    main()
