"""Draw the hero figure: how the three-word values f_b approach the infimum.

The 300 dpi canvas measures about 6.51 by 1.73 inches. The legend and
tie annotation use 7 pt type. Ratios are exact until plotted. Section 6
gives the formula for b >= 3. The binary curve uses Woryna's exact count
cited in Sections 8 and 9.
"""

# Standard Library
import hashlib
from fractions import Fraction
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

here = Path(__file__).resolve().parent
ink, teal, muted, rule = '#162F46', '#07675E', '#445E70', '#CBD8D8'
colours = {2: '#B5462E', 3: teal, 4: ink, 5: '#7A5BA6', 8: muted}


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def f_11c(b, c):
    """f_b(1,1,c) for b >= 3, from Lemma 13 with j = 2."""
    t = Fraction(1, b)
    return (1 - 2 * t - t**c) * (1 - 2 * t) / (1 - (2 * t)**c)


def f_2_12c(c):
    """f_2(1,2,c) for c >= 3, from Woryna's exact count of UD_2(1,2,c)."""
    ud = 3 * 2**(c + 1) - 2 * fib(c + 4) - 2 * (c % 2)
    return Fraction(2**(c - 2) - 1, ud)


def infimum(b):
    return Fraction(1, 24) if b == 2 else (1 - Fraction(2, b))**2


def series():
    out = {2: [(c, f_2_12c(c) / infimum(2)) for c in range(3, 19)]}
    for b in (3, 4, 5, 8):
        lo = 2 if b == 3 else 1
        out[b] = [(c, f_11c(b, c) / infimum(b)) for c in range(lo, 19)]
    return out


def main():
    plt.rcParams.update({'font.family': 'Nimbus Sans', 'font.size': 8,
                         'mathtext.fontset': 'dejavusans'})
    fig = plt.figure(figsize=(1953 / 300, 520 / 300), dpi=300)
    ax = fig.add_axes((0.075, 0.24, 0.44, 0.68))
    data = series()
    for b, pts in data.items():
        xs = [c for c, _ in pts]
        ys = [float(v) for _, v in pts]
        label = r'$b=2$, $(1,2,c)$' if b == 2 else rf'$b={b}$, $(1,1,c)$'
        ax.plot(xs, ys, marker='o', ms=2.4, lw=1.0, color=colours[b],
                label=label)
    ax.axhline(1.0, color=muted, lw=0.8, ls='--')
    ax.set_xlim(0.5, 18.5)
    ax.set_ylim(0.9, 1.62)
    ax.set_xticks([1, 3, 6, 9, 12, 15, 18])
    ax.set_xlabel(r'longest length $c$ of the three-word profile',
                  labelpad=1.5)
    ax.set_ylabel(r'$f_b\,/\,\xi_{b,4}$', labelpad=1.5)
    ax.tick_params(length=2, pad=1.5)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    ax.legend(loc='upper right', fontsize=7, frameon=False, ncol=2,
              handlelength=1.4, columnspacing=0.8, labelspacing=0.2)
    ax.annotate(r'tie at $b=4$, $c=1$', xy=(1, 1.0), xytext=(1.5, 0.915),
                fontsize=7, color=ink, va='bottom', ha='left')

    tx = fig.add_axes((0.56, 0.02, 0.43, 0.96))
    tx.axis('off')
    lines = [
        (0.92, r'$\xi_{2,4}=1/24$', 11, ink),
        (0.74, r'$\xi_{b,4}=(1-2/b)^2\quad(b\geq 3)$', 11, ink),
        (0.56, 'no admissible four-word profile attains the infimum', 8, muted),
        (0.34, r'$\xi_{b,m+1}=\inf\,\{(1-K_b(L))\,\rho_b(L)\}$', 10,
         teal),
        (0.17, r'over $m$-word profiles $L$ with $K_b(L)<1$', 8, muted),
    ]
    for y, text, size, colour in lines:
        tx.text(0.05, y, text, fontsize=size, color=colour, va='center',
                ha='left', transform=tx.transAxes)
    tx.plot([0.0, 0.0], [0.06, 0.98], color=rule, lw=1.2,
            transform=tx.transAxes, clip_on=False)

    out = here / 'hero.png'
    fig.savefig(out, dpi=300)
    plt.close(fig)
    (here / 'hero.out').write_text(
        f'{out.name}: {out.stat().st_size} bytes, sha256 '
        f'{hashlib.sha256(out.read_bytes()).hexdigest()}\n')


if __name__ == '__main__':
    main()
