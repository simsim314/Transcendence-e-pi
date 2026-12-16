# An elementary proof of the transcendence of $e^a\pi^b$

Michael Simkin

For rational numbers $a$ and $b$ with $(a,b)\ne(0,0)$, the positive real number $e^a\pi^b$ is transcendental over $\mathbb{Q}$. In particular, $e\pi$, $e/\pi$, and $\pi/e$ are transcendental.

The article gives a complete proof for readers with undergraduate algebra and complex analysis. It first proves the transcendence of $e$ using an exponential polynomial. For $x=\pi e^\lambda$ with $\lambda$ rational, inversion of Eisenstein series gives a universal limit on how many initial coefficients can vanish together. Assuming $x$ algebraic lets us choose an auxiliary function whose integer coefficients vanish beyond that limit. Page 5 of the article works backward from this contradiction to the construction.

- [LaTeX source](tex/main.tex)
- [Lean theorem](lean/MixedPowers.lean)
- [Lean build and verification notes](lean/README.txt)
- [Verification transcript](lean/verification.txt)

## Build the article

Run pdfLaTeX twice from the `tex` folder to resolve the references.

```sh
cd tex
pdflatex -halt-on-error -no-shell-escape main.tex
pdflatex -halt-on-error -no-shell-escape main.tex
```

## Check the formal proof

Use elan to select the Lean toolchain pinned in [lean/lean-toolchain](lean/lean-toolchain). The main declaration is `MixedPowers.transcendental_e_pi`.

```sh
cd lean
lake build MixedPowers
lake env lean ArticleAudit.lean
lake env lean ArticleReplay.lean
```

The article derives the Eisenstein transformation laws in its appendices. The Lean project obtains those same laws from mathlib.
