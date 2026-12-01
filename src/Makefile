CC      ?= gcc
CFLAGS  ?= -O3 -Wall -Wextra
OMP     ?= -fopenmp

FLINT_LIBS ?= -lflint -lgmp -lm
GMP_LIBS   ?= -lgmp -lm

TARGETS = audit_m130_arb terras_super_ladder krasikov_jacobi_cert

.PHONY: all verify clean

all: $(TARGETS)

audit_m130_arb: audit_m130_arb.c
	$(CC) $(CFLAGS) -o $@ $< $(FLINT_LIBS)

terras_super_ladder: terras_super_ladder.c
	$(CC) $(CFLAGS) $(OMP) -o $@ $< $(GMP_LIBS)

krasikov_jacobi_cert: krasikov_jacobi_cert.c
	$(CC) $(CFLAGS) $(OMP) -o $@ $< $(FLINT_LIBS)

verify: audit_m130_arb terras_super_ladder krasikov_jacobi_cert
	./audit_m130_arb
	./terras_super_ladder 0
	./krasikov_jacobi_cert 15

clean:
	rm -f $(TARGETS)
