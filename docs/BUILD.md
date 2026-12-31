# Building the paper

Use a TeX distribution with pdfLaTeX, the AMS classes and fonts, geometry, microtype and hyperref. The [source](../source/Type_A_Isospectral_Commuting_Variety.tex) contains the bibliography.

From the directory containing README.md, run

```sh
mkdir -p build
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=build source/Type_A_Isospectral_Commuting_Variety.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=build source/Type_A_Isospectral_Commuting_Variety.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=build source/Type_A_Isospectral_Commuting_Variety.tex
```

The first pass records the labels. The next two resolve references and stabilize page numbers. The output is `build/Type_A_Isospectral_Commuting_Variety.pdf`. The [included PDF](../Type_A_Isospectral_Commuting_Variety.pdf) remains unchanged.
