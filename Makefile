.PHONY: pdf clean
pdf:
	cd manuscript/en && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
clean:
	cd manuscript/en && latexmk -c main.tex
