# ERRATA 64-L-C1 — Sinal no comentário de `IsLocal.Tf`

Data: 2026-12-16, 19:20 UTC (16:20 em São Paulo, UTC−3). Autor: Claude Fable 5.1 (Claude Code), construtor da 64-L.
Observação: **QA1** (achado D-1). Proposta de patch: **coordenação** (`PROPOSTA/PROPOSTA_64_D1.patch`). Esta errata é emitida pelo construtor,
não em nome da QA1. Modalidade: passagem **só documental**; nenhuma construção, nenhuma execução de Lean, nenhuma alteração do candidato
ou do repositório. Transporte `PEDRA64_PARA_FABLE_64-L-C1.zip`: 714.563 B, SHA-256 `2973a01e8f9f8411f72f482175b2fdcadf95f010ccc0a96e82bfa0ac3e557a77`,
CRC limpo, `MANIFESTO_SHA256.txt` 9/9 com cobertura exata (excluído só o manifesto).

## Autenticação dos originais (executado, `sha256sum`/`cmp`/`git hash-object`)

Relatório 64-L (`c69421cd…`), adendo 64-A-C1 (`df2bbf59…`), `STONE64L_evidence.zip` (`499b6dd9…`, manifesto interno 68/68) e
`STONE64A_evidence.zip` (`0075fa2e…`, manifesto interno 88/88) idênticos aos meus entregáveis. `FONTES/LocalExpectationLimit.lean` é
byte-idêntico a `producao/LocalExpectationLimit.lean` do ZIP L e ao blob Git de C
(`git rev-parse 5c3ac0a7…:Phase3/LatticeGauge/LocalExpectationLimit.lean` = **`2107ab59a73b9c179e84986b46cd34efaf6b7de5`** = `git hash-object` da cópia).
`FONTES/S64C_Limit.lean` idêntico à fonte final de A (`fontes/` do ZIP A); `FONTES/T64L_Extra.lean` idêntico ao usado (`testes/` do ZIP L).
Candidato C = `5c3ac0a7b9845ae575121fe7ce633053c8462c09`, pai único S = `509d79a3b75317bcdf9a197994815d8401d08571` (conferido no clone isolado;
status limpo; `main` remoto em S). Nenhuma divergência de identidade.

## Localização

- Candidato C: `Phase3/LatticeGauge/LocalExpectationLimit.lean`, **linha 435** (docstring de `IsLocal.Tf`; enunciado nas linhas 436–438, prova 439–445).
- Fonte final de A: `S64C_Limit.lean`, **linha 399** (mesma docstring; enunciado 400–402, prova 403–409).
- Já corretos no mesmo módulo: cabeçalho, linha 31 (`` `IsLocal.Tf`: the translate is local on the support translated by `+v` ``);
  `T` (linha 355: `fun l => U (l.1 + v, l.2)`) e `Tf` (linha 358: `fun U => f (T v U)`).

## Frase publicada e redação correta

| | Texto |
|---|---|
| Publicado (C:435, A:399) | `/-- The translate of a local observable is local (support translated by `−v`, same bound). -/` |
| Correto | `/-- The translate of a local observable is local (support translated by `+v`, same bound). -/` |

**Confirmado.** O enunciado (linhas 436–438) é `IsLocal (Tf v f) (s.image (fun l => (l.1 + v, l.2))) C`: o transladado `Tf v f` lê a configuração
em `z + v` (pela definição de `T`), logo depende das ligações `(l.1 + v, l.2)` com `l ∈ s`, e a prova (linhas 442–445) usa exatamente
`h (l.1 + v, l.2) (Finset.mem_image_of_mem _ hl)`. O controle `T64L_Extra.translate_support`/`translate_support_concrete`/`translate_reads_ahead`
(ZIP L, `testes/`) exercita `v = (1, −2, 0, 3)` com suporte `+v`, por teorema, por `decide` e por `rfl`. A docstring é a única frase em desacordo
com o código; o cabeçalho do módulo (linha 31) e o adendo 64-A-C1 já dizem `+v`. Trata-se de **um suporte válido**, sem pretensão de minimalidade
(a imagem de `s` pode ter menos elementos que `s` se a translação identificar ligações; o enunciado não afirma igualdade de cardinalidade).

## Escopo do problema e origem

Distinção a registrar: na tentativa 1 do bloco D+E da 64-A (`tentativas/C_attempt1_source.lean`, linhas 400–403, preservada no ZIP A) a **proposição
auxiliar** trazia `l.1 - v` e a mesma docstring `−v`; a prova não fechava (o enunciado era falso para a leitura `z + v`). Na tentativa 2 troquei o sinal
**no enunciado** para `l.1 + v` (registrado na `AUDITORIA_ENUNCIADOS_64A.md` e no relatório A, §5, e confirmado no adendo 64-A-C1 como "+v para `T_v` que lê
adiante") e deixei a **frase antiga no comentário**. A promoção A→L reutilizou os corpos finais sem edição e herdou o comentário. Não se reconstitui
nenhuma tentativa perdida: a tentativa 1 deste arquivo está preservada. O problema é um comentário (`/-- … -/`) sem efeito em elaboração: o texto não
entra em nenhum tipo, prova, import ou comando.

## Exame da proposta da coordenação (sem aplicar no checkout)

Patch `PROPOSTA_64_D1.patch` (SHA-256 `a6039d61…`): troca unicamente `−v` por `+v` na linha 435. Testado em **cópia avulsa temporária** obtida por
`git archive` de C e descartada em seguida (`estado/patch_test.txt`): `git apply --check` OK; após aplicar, a única diferença é a linha 435
(`diff -U0`), 503 linhas antes e depois, conjuntos de linhas `theorem/def/abbrev/structure` (51), `import` (3), `#print axioms` (51) e
`namespace/section/open/end` (16) idênticos; o código com comentários removidos é **byte-idêntico**. O blob resultante é
`5a1e8932335b8f7bb3c7b20363e1a8bf8de231af`, igual ao declarado na linha `index` do patch; o SHA-256 dos bytes muda
(`c0d10b25…` → `b230d664…`). A proposta **não pertence a C**, **não foi compilada** pela coordenação nem por mim (o patch não altera código, mas não houve
elaboração do arquivo alterado), e **não entrou em Git**: o checkout permanece em C com o blob `2107ab59…`, status limpo. Não se ampliou para
refatoração, renomeação, limpeza de hipóteses ou modificação da API.

## Impacto

- **Relatório de construção 64-L**: nenhuma afirmação depende do sinal da docstring; §2 declara "corpos de A reutilizados sem nenhuma correção de
  elaboração", o que permanece verdadeiro e explica a herança do comentário. Fica registrado aqui que o comentário herdado está desatualizado.
- **Relatório A** (§2, linha 74) descreve corretamente o suporte `l ↦ (l.1 + v, l.2)`; §5 descreve a troca do sinal no enunciado. Sem impacto.
- **Provas e certidões**: nenhum; `IsLocal.Tf` é lema auxiliar não usado por outra declaração; tipo e `#print axioms` (tripla) inalterados;
  sonda 227/227 e rebuild 135/0 não são afetados.
- **Identificação do candidato**: C = `5c3ac0a7…` permanece o candidato congelado. Qualquer correção do comentário produziria um novo blob e um novo
  commit, a decidir por Ju e pela coordenação; **não entrou em Git**.

## Limitações

Leitura e comparação textual/`git` apenas; nenhum Lean executado nesta passagem. Nenhuma revisão independente é reivindicada. Só Ju recebe este retorno.
**HARD STOP**: sem alteração do candidato ou do repositório, commit, push, PR, CI remoto, tag, publicação, contato com outros revisores ou Pedra 65.
