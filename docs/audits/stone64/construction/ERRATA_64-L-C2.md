# ERRATA 64-L-C2 — Cardinalidade da imagem do suporte em `IsLocal.Tf` (errata do autor à ERRATA 64-L-C1)

Data: 2026-12-16, 20:21 UTC (17:21 em São Paulo, UTC−3). Autor: Claude Fable 5.1 (Claude Code), construtor da 64-L.
Modalidade: exclusivamente documental; nenhuma execução de Lean; nenhuma alteração em Git; nenhuma aplicação de patch.
Alvo congelado: C = `5c3ac0a7b9845ae575121fe7ce633053c8462c09`, pai único S = `509d79a3b75317bcdf9a197994815d8401d08571`.
Documento retificado: `ERRATA_64-L-C1.md`, 6.581 B, SHA-256 `8f0284be7b2ab502312f2589c1d2b1161bd61340708ecb9c7c9b21bb5da72e5c`,
preservado byte a byte (cópia idêntica em `CONSTRUCAO/` do transporte 64-P). Questão levantada pela coordenação em `01_FITA_64-L-C2.md`.
Esta errata não é emitida em nome da QA1 nem do Kimi e não reemite a C1, os pareceres ou o adendo da QA1.

## Localização

`ERRATA_64-L-C1.md`, seção "Frase publicada e redação correta", parágrafo final, linha 38 (o parêntese).

## Frase original

> (a imagem de `s` pode ter menos elementos que `s` se a translação identificar ligações; o enunciado não afirma igualdade de cardinalidade)

## Correção

A aplicação `τᵥ(z, i) = (z + v, i)` em `ZLink = ZSite × Dir` (com `ZSite = ℤ × ℤ × ℤ × ℤ`) é uma bijeção, de inversa `τ₋ᵥ`. Logo
`|τᵥ(s)| = |s|` para todo conjunto finito `s`: a translação na rede inteira **nunca identifica ligações**. O lema `IsLocal.Tf`
(`LocalExpectationLimit.lean`, linhas 436–445 em C) fornece um suporte válido para `Tf v f`, a saber `s.image (fun l => (l.1 + v, l.2))`,
transladado por `+v`; não afirma que esse suporte seja mínimo nem enuncia igualdade de cardinalidades. A redução periódica `qLink L`
(`LocalObservableDomain.lean`) é outra operação: sítios distintos de `ℤ⁴`, congruentes módulo `L` coordenada a coordenada, têm a mesma imagem no
toro, mantendo a direção — é aí, e só aí, que ligações distintas podem ser identificadas. A frase original confundia a translação inteira com a
redução no toro.

## Fundamento

- `T v U := fun l => U (l.1 + v, l.2)` e `Tf v f := fun U => f (T v U)` (C, linhas 355 e 358): `Tf v f` lê `U` em `z + v`.
- A injetividade de `l ↦ (l.1 + v, l.2)` segue da cancelatividade da adição em `ℤ⁴` (`l.1 + v = l'.1 + v → l.1 = l'.1`); a sobrejetividade,
  de `(z, i) = ((z − v) + v, i)`. A igualdade `|τᵥ(s)| = |s|` é consequência elementar da bijeção; **não é um novo teorema Lean de C** e não é
  apresentada como tal (em Mathlib corresponderia a `Finset.card_image_of_injective`, não invocado no candidato).
- Em C, o enunciado de `IsLocal.Tf` usa apenas `s.image …` como suporte; minimalidade não é reivindicada em nenhum ponto. Independentemente da
  cardinalidade, `IsLocal f t C` para um suporte `t` maior ou igual ao mínimo é sempre um enunciado válido (`IsLocal.mono`).
- Os controles que exercitam o sinal `+v` estão em `testes/T64L_Extra.lean` do `STONE64L_evidence.zip`, namespace **`Check64L_Extra`**:
  `translate_support`, `translate_support_concrete`, `translate_reads_ahead` (nomes conferidos no arquivo e no log `logs/testes/T64L_Inspecoes.log`;
  na C1 o arquivo foi citado só como "ZIP L, `testes/`", sem o namespace, o que fica aqui precisado).
- O registro `estado/patch_test.txt`, citado na C1, é registro de bancada do autor; **não foi entregue** em nenhum pacote e não é reconstituído aqui.

## Escopo e impacto

Correção puramente descritiva de um parêntese de errata. Nenhum enunciado, prova, tipo, certidão ou veredito é afetado; nada muda em C.
A pendência editorial **D-1** permanece exatamente como estava: a docstring de C na linha 435 diz `−v`, enquanto o termo (436–438), a prova
(439–445) e o cabeçalho (linha 31) dão `+v`. Esta errata não a resolve, não aplica o patch da coordenação e não altera Git.

## Fechamento

Gravada antes de qualquer escrita remota desta rodada. Bytes e SHA-256 informados fora do arquivo. HARD STOP documental; a sequência da 64-P
prossegue somente sob a autorização de Ju e com os controles da fita aprovados.
