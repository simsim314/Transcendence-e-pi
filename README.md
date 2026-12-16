# An elementary proof of the transcendence of $e^a\pi^b$

**Michael Simkin**

For rational numbers $a,b$ with $(a,b)\ne(0,0)$, the number $e^a\pi^b$ is transcendental over $\mathbb{Q}$. In particular, $e\pi$, $e/\pi$, and $\pi/e$ are transcendental. The article gives a self-contained proof for readers with undergraduate algebra and a first course in complex analysis. Its contribution is the elementary proof and exposition of a theorem that follows from a stronger result.

## Read the proof

Start with the one-page overview for $\pi e^\lambda$ on page 5. It explains which zeros we need, what limits their number, and how algebraicity would force us past that limit. For $\pi$ itself, take $\lambda=0$.

- [Full article (PDF)](tex/Simkin-Elementary-Proof.pdf)
- [Page 5 overview (PDF)](tex/Overview-page-5.pdf)
- [LaTeX source](tex/main.tex)
- [arXiv submission metadata](tex/arxiv-metadata.txt)

The article begins with a proof for $e$ using an exponential polynomial. For the mixed case, write $e^a\pi^b=(\pi e^{a/b})^b$ when $b\ne0$. The goal is to show that $x=\pi e^\lambda$ is transcendental for every rational $\lambda$.

1. Build an auxiliary function whose derivatives at $t=0$ give power series with integer coefficients.
2. Use inversion and a determinant to bound how many initial coefficients can vanish together.
3. Assume $x$ is algebraic. Inversion gives another expression for the auxiliary function. In that expression, powers of $x$ are the only scalars that need to be reduced in a rational basis. This lets us choose a nonzero integer vector by solving a finite system of linear equations.
4. Use the imposed zeros to make the original series small on a short arc. The maximum principle then forces more initial coefficients to vanish than the bound allows.

## Check the Lean proof

The main theorem is [`MixedPowers.transcendental_e_pi`](lean/MixedPowers.lean). The [Lean project notes](lean/README.txt) map the article's proof to the modules and explain the [verification transcript](lean/verification.txt). The article derives the Eisenstein transformation laws in its appendices. The formal proof uses the corresponding results in mathlib.

With elan installed, run these commands from a checkout. The [toolchain file](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) pin Lean and its dependencies.

```sh
cd lean
lake build MixedPowers
lake env lean ArticleAudit.lean
lake env lean ArticleReplay.lean
```

## Build the PDF

Run pdfLaTeX from the `tex/` directory. Repeat the command if LaTeX reports that references have changed.

```sh
cd tex
pdflatex -halt-on-error -no-shell-escape main.tex
pdflatex -halt-on-error -no-shell-escape main.tex
```
