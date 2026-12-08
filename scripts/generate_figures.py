#!/usr/bin/env python3
"""Generate clean 3-panel publication figure for Mission #4."""
from __future__ import annotations

import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main() -> int:
    out_dir = Path(__file__).resolve().parent.parent / "paper" / "figures"
    out_dir.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.2,
        "axes.titlesize": 9.8,
        "axes.labelsize": 9.0,
        "legend.fontsize": 7.6,
        "xtick.labelsize": 8.0,
        "ytick.labelsize": 8.0,
        "axes.linewidth": 0.9,
        "grid.alpha": 0.25,
    })

    fig, axes = plt.subplots(1, 3, figsize=(13.8, 4.2), dpi=300)
    fig.subplots_adjust(left=0.055, right=0.985, top=0.86, bottom=0.17, wspace=0.29)

    # Panel (a): Balanced-Coset Frobenius Sharpness Ratio (p+1)/p > 1 & Unsolvable S_5, S_6 Milestones
    ax = axes[0]
    primes = np.array([5, 7, 11, 13, 17, 19, 23, 29, 31], dtype=float)
    ratios = (primes + 1.0) / primes
    ax.plot(primes, ratios, "o-", color="#1f77b4", lw=1.6, ms=5.0, label=r"Universal ratio $(k{+}1)T_2/n^2 = (p{+}1)/p$")
    ax.axhline(1.0, color="#c0392b", linestyle="--", lw=1.2, label=r"All-$t$ sharpness threshold ($1.0$)")
    ax.fill_between(primes, 1.0, ratios, color="#aed6f1", alpha=0.35)

    # Highlight our 4 certified non-abelian / unsolvable milestones
    milestones = [
        (5, 6 / 5, r"$F_{20}$ ($S_4$, $d{=}16$)", (7.2, 1.215)),
        (7, 8 / 7, r"$F_{21}$ ($S_3$) & $F_{42}$ ($S_6$)", (11.2, 1.168)),
        (11, 12 / 11, r"$F_{55}$ ($S_5$ unsolv., $d{=}45$)", (14.2, 1.120)),
    ]
    for px, py, txt, xytext in milestones:
        ax.plot([px], [py], "D", color="#c0392b", ms=6.2, zorder=5)
        ax.annotate(
            txt, xy=(px, py), xytext=xytext,
            fontsize=7.3, fontweight="bold", color="#78281f",
            bbox=dict(boxstyle="round,pad=0.22", fc="#fdedec", ec="#c0392b", lw=0.7),
            arrowprops=dict(arrowstyle="->", color="#922b21", lw=0.85),
        )
    ax.set_title(r"(a) Frobenius $\mathrm{AGL}(1,p)$ / $\mathrm{AGL}^+(1,p)$ Margin", fontweight="bold", pad=8)
    ax.set_xlabel(r"Prime $p$")
    ax.set_ylabel(r"Sharpness ratio $(k+1)T_2 / n^2$")
    ax.set_xlim(3.5, 32.5)
    ax.set_ylim(0.98, 1.255)
    ax.grid(True)
    ax.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): Universal Seidel Higher-Trace Congruence Tower (k=3..10, log2 scale)
    ax = axes[1]
    ks = np.arange(3, 11)
    odd_gcds = np.array([12, 16, 20, 24, 28, 32, 12, 40], dtype=float)
    even_gcds = np.array([24, 64, 160, 192, 896, 1024, 1536, 5120], dtype=float)
    w = 0.36
    ax.bar(ks - w / 2, odd_gcds, width=w, color="#e67e22", edgecolor="#1c2833", lw=0.7, label=r"Odd $N$: $\gcd(\mathrm{Tr}(A^k)-N^k)$")
    ax.bar(ks + w / 2, even_gcds, width=w, color="#2980b9", edgecolor="#1c2833", lw=0.7, label=r"Even $N$: $\gcd(\mathrm{Tr}(A^k)-N^k)$")
    ax.set_yscale("log")
    ax.plot(ks - w / 2, 4 * ks, "k--", lw=1.0, alpha=0.65, label=r"Linear law $4k$ (fails at $k{=}9$)")
    ax.annotate(
        r"$k{=}9$: $12 < 36$" + "\n" + r"($\mathrm{rad}_{\mathrm{odd}}(9){=}3$)",
        xy=(9 - w / 2, 12), xytext=(6.2, 4.0),
        fontsize=7.2, fontweight="bold", color="#922b21",
        bbox=dict(boxstyle="round,pad=0.22", fc="#fdedec", ec="#c0392b", lw=0.7),
        arrowprops=dict(arrowstyle="->", color="#922b21", lw=0.85),
    )
    for xk, vo, ve in zip(ks, odd_gcds, even_gcds):
        ax.text(xk - w / 2, vo * 1.15, f"{int(vo)}", ha="center", va="bottom", fontsize=6.2, color="#935116", fontweight="bold")
        ax.text(xk + w / 2, ve * 1.15, f"{int(ve)}", ha="center", va="bottom", fontsize=6.0, color="#154360", fontweight="bold")
    ax.set_title(r"(b) Seidel Higher-Trace Congruence Tower", fontweight="bold", pad=8)
    ax.set_xlabel(r"Moment order $k$")
    ax.set_ylabel(r"Exact trace modulus (log scale)")
    ax.set_xticks(ks)
    ax.set_ylim(2.2, 22000)
    ax.grid(True, axis="y")
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (c): Beyond-Rayleigh r=3 Cubic-Lattice Obstructions (D_7 d=11 & F_21 d=25)
    ax = axes[2]
    # Plot normalized cubic discriminant Delta(e3)/Delta_max around the lower boundary e3_lo vs f(mu) upper bound!
    # Show D_7 (d=11, N_0=15): Delta >= 0 forces e3 >= -177, f(mu_7) ~ -176.66 forces e3 <= -177 => singleton -177 killed by mod 12!
    # Show F_21 (d=25, N_0=36): Delta >= 0 forces e3 >= -818, f(mu_21) ~ -818.06 forces e3 <= -819 => EMPTY!
    xs = np.linspace(-180.5, -174.5, 300)
    disc_d7 = (-27.0 * xs**2 + 1156.0 * xs + 1052672.0) / 1000.0
    mu7 = 1.0 / math.sin(math.pi / 14.0)
    fmu7 = mu7**3 + mu7**2 - 64.0 * mu7  # ~ -176.6592
    ax.plot(xs, disc_d7, "-", color="#1f77b4", lw=1.8, label=r"$\Delta(e_3)/10^3$ on $D_7$ ($d{=}11, N_0{=}15$)")
    ax.axhline(0.0, color="#34495e", lw=0.9)
    ax.axvline(fmu7, color="#c0392b", linestyle="--", lw=1.4, label=rf"$f(\mu_7) \approx {fmu7:.2f}$ ($\lambda_{{\max}}\leq\mu_7$)")
    ax.axvspan(-177.22, fmu7, color="#d5f5e3", alpha=0.55, label=r"Real-root $\leq \mu_7$ window")
    # Mark integer points -179, -178, -177, -176
    ints = np.array([-179, -178, -177, -176, -175], dtype=float)
    dvals = (-27.0 * ints**2 + 1156.0 * ints + 1052672.0) / 1000.0
    for xv, yv in zip(ints, dvals):
        if int(xv) == -177:
            ax.plot([xv], [yv], "X", color="#c0392b", ms=8.5, zorder=6)
        else:
            ax.plot([xv], [yv], "o", color="#7f8c8d", ms=4.5, zorder=5)
    ax.annotate(
        r"Unique $e_3{=}{-}177$" + "\n" + r"killed: $\mathrm{Tr}(A^3)\equiv 0 \neq 3\ (\mathrm{mod}\ 12)$",
        xy=(-177, dvals[2]), xytext=(-179.9, 13.5),
        fontsize=7.1, fontweight="bold", color="#78281f",
        bbox=dict(boxstyle="round,pad=0.22", fc="#fdedec", ec="#c0392b", lw=0.7),
        arrowprops=dict(arrowstyle="->", color="#922b21", lw=0.85),
    )
    ax.set_title(r"(c) $r{=}3$ Cubic-Lattice Kill Beyond $E_{\mu}>0$", fontweight="bold", pad=8)
    ax.set_xlabel(r"Integer cubic constant term $e_3 \in \mathbb{Z}$")
    ax.set_ylabel(r"Cubic discriminant $\Delta(e_3) / 10^3$")
    ax.set_xlim(-180.2, -174.8)
    ax.set_ylim(-25, 28)
    ax.grid(True)
    ax.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=6.9)

    pdf_path = out_dir / "fig1_nonabelian_seidel.pdf"
    png_path = out_dir / "fig1_nonabelian_seidel.png"
    fig.savefig(pdf_path, bbox_inches="tight")
    fig.savefig(png_path, bbox_inches="tight", dpi=240)
    plt.close(fig)
    print(f"Saved {pdf_path} ({pdf_path.stat().st_size} bytes)")
    print(f"Saved {png_path} ({png_path.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
