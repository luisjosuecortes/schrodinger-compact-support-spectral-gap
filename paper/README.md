# Rebuild the article

The PDF is generated from `main.tex` and `refs.bib`.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The final bibliography `main.bbl` is included. Run these commands from
this directory. The final PDF build logs are in `../verification/`.
