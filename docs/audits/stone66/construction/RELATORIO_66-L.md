# RELATÓRIO 66-L — Construção local do candidato da Pedra 66 (regra de Wilson na rede inteira)

**Fitas:** 66-A-C1 (documental) e 66-L (construção), transporte `PEDRA66_PARA_FABLE_66-L.zip` (5.391.286 B, SHA-256 `a21d24dbf8a8931c3e3141f719f31c33dbb09a6c6c05c595d27f93f5cd1b3463`, manifesto 9/9, cobertura exata, CRC OK).
**Base:** S = `eb0a3d86b65997e0971ceb4255003e9e7c29ba49` (= `main` = `zenodo-v65`, Release publicada 2026-12-18T20:26:43Z).
**Candidato:** **C = `74a4ed7325f6dee9fdf504b55064fd99360def15`**, branch local `stone66`, pai único S, árvore `35b4861b43638b6b94afa1cd4fdabe5c4c67f9a3`. **Sem push.** HARD STOP antes da QA1.

## 1. Etapa Zero
- Originais em `originais/` conferidos pelos hashes fixados em `conferir66.py` (os três iguais aos meus congelados da A); `conferir66.py a`: **PASS** ("284/284 + 221/221; 74 tentativas; 67 env; C0/C1/C2 91/3/3; 3182 LF, 272 + 52, tipos e axiomas 324/324; QA1-65 140/0; 1017; 114 blocos").
- Remoto só leitura: `main` e `zenodo-v65` em S (início 10:09Z e fim 10:39Z); pais de S `5f488d0b…`, `0d64a724…`; árvores raiz/Phase3/LatticeGauge iguais às da fita; PR #63 merged com merge-commit S; run 555 `success` em S; Release `zenodo-v65` publicada, 4 ativos; **116 branches, nenhum `stone66`**; 0 PRs abertos; nenhum `stone66` local nas bancadas anteriores.
- Cópia limpa e isolada clonada do remoto em S (`state/clean_clone_S.txt`): manifesto `c376bbe9…`, 9 pins, toolchain v4.15.0, 140 fontes.
- Cache de dependências: `.lake/build` da bancada da A (clone em S) e `packages` apontando para o cache Mathlib `9837ca9d` (`state/cache_origin.txt`). Nenhum `lake update`.

## 2. 66-A-C1
`ADENDO_66-A-C1.md` responde aos cinco grupos. Veredito: **só redação, contagem de resumo e alcance de afirmação**, todos confirmados nos originais (ex.: `converge`/`transfer` são do Core da A; limiar `2(d+1)+1 ≤ L` nos blocos e `2 ≤ L` + `2d+1 ≤ L` no elo; `integral_ker` sem alegação de integrabilidade; 324 comandos reais; C2 com 3 tipos e 4 certificados; 4 Built / 98 Replayed no log da bancada; `pato66.py` executado, S₃ em Lean não). Nenhuma divergência de mérito ou integridade; originais preservados.

## 3. Construção
| Fonte da A | Módulo | Decl. | Linhas LF |
|---|---|---:|---:|
| W66_Geometry | `WilsonIncidentGeometry.lean` | 42 | 523 |
| W66_Resample | `WilsonProductResampling.lean` | 31 | 405 |
| W66_Core | `WilsonSingleLinkLaw.lean` | 47 | 518 |
| W66_Pato | `WilsonSignResponse.lean` | 58 | 590 |
| W66_Block | `WilsonBlockLaw.lean` | 57 | 626 |
| W66_DLR | `WilsonDLRSpec.lean` | 37 | 465 |

Fonte de promoção: `STONE66A_evidence/01_fontes_finais/` (extraído do original; byte-idêntico à bancada). Transformação mecânica (`08_ferramentas/promote.py`): renomear, imports públicos, cabeçalho no padrão v65 (pergunta, enunciado com hipóteses e limiares, "o que é e não é", higiene), rodapé com um `#print axioms` por nome (272), seis globs acrescentados ao fim da linha existente de `Phase3/lakefile.toml`. Corpos de prova e tipos intocados. **Sete caminhos, modo 100644; os 140 fontes anteriores, workflow, docs, manifesto e pins inalterados** (árvores `.github` e `docs` iguais em S e C).

**Mudanças de registro** (as duas autorizadas, e só elas): `scoped instance instStandardBorelSpaceSign` em `WilsonSignResponse`; `theorem ker_isProbabilityMeasure` em `WilsonDLRSpec` (uso local por `haveI` mantido). **Diferença documental adicional**: cinco docstrings de corpo com a marca "Alvo A/C/D" passaram a "Target A/C/D" (comentários, sem efeito em prova ou tipo; registrado na matriz e no diff).

**Cabeçalhos**: não trazem identificador de modelo (crédito "Claude Code (constructor instance)"), por regra desta sessão; os módulos v65 trazem o identificador. Divergência de forma registrada para a decisão da coordenação.

**Censo README** (regex do README, `scoped instance` não casa): **271 novas / 2.805 no total**, exatamente a previsão; 146 módulos, 50.423 linhas, 1.289 `#print axioms` em arquivo.

## 4. Build dirigido e controles fora da árvore
- `lake build` dos seis módulos (`04_build_dirigido/build_six.log`): rc=0, **6 Built**, 0 erros, **0 avisos nos seis**; 272 certidões nos módulos novos, todas em subconjuntos do trio, iguais nome a nome às da A (`state/axioms_six_vs_A.txt`): 254 triplas, 10 `{propext, Quot.sound}`, 1 `{propext}`, 7 vazias. O log inclui os replays da cadeia de dependências (avisos de Mathlib/v65 herdados).
- Pasta privada fora do Git (`ctrl/`), sem oleans `W66_*`, `LEAN_PATH` do projeto + diretório privado:
  - `T66L_Tests` (T1–T10, 52 decl.): **rc=0, 0 erros, 0 avisos**, 1ª execução.
  - `T66L_Sonda` (324 nomes): **rc=0, 0/0**; `conferir66.py sonda`: **PASS** "324 nomes, tipos impressos e listas iguais".
  - `T66L_Pontes` (P1–P8): 1ª execução **rc=1**, um erro de elaboração em P4 (`rw` não achou `Pato.tp ℓ p U`: aplicações de lambda não beta-reduzidas em `hs` após `Finset.sum_erase_add`). Reparo em cópia privada, **uma linha** (`simp only [] at hs`), diff em `03_controles/T66L_Pontes.repair.diff`; alvos, tipos e hipóteses inalterados. 2ª execução **rc=0, 0/0; 8/8 tipos impressos; 8/8 certidões na tripla; 0 `sorryAx`**. Nenhuma mudança de núcleo, hipótese ou mapa foi necessária.
- Matriz de controles: `07_matrizes/MATRIZ_CONTROLES_66L.tsv`. Oito controles **não** são prova da simetria do vértice; nada de S₃, mistura ou unicidade.

## 5. Rebuild e congelamento
- Nova cópia limpa (clone em S + só o diff final, `Phase3/.lake` apenas com o symlink `packages`, sem `build`): `lake build` integral, **rc=0, 13m47s** (`05_rebuild_limpo/rebuild_full.log`).
- `conferir66.py limpo`: **PASS "146/0; 114 blocos; 1289 nomes = 1017 anteriores + 272 do núcleo"**. Leitura própria (`read_rebuild.py`): 146 Built distintos / 0 Replayed; 0 erros; 114 blocos de aviso herdados **idênticos como multiconjunto** ao log QA1-65 autenticado (`8c151bb7…da14`, extraído da v65 dentro do transporte da A); 0 avisos nos seis; 1.289 certidões, as 1.017 herdadas com módulo, posição e lista preservados; 272 novas; nenhuma fora do trio; 0 `sorryAx`.
- Árvore da cópia reconstruída (`35b4861b…`) **igual** à árvore do commit. `git diff --check` limpo; sem CR.
- **Commit único local** `74a4ed73…`, pai S, identidade do ambiente, trailers usuais; cabeçalho `gpgsig` presente (formato ssh); **status `N`: assinatura não verificada aqui** (sem `allowedSignersFile`); nenhuma autenticação é alegada.
- Bundle incremental `stone66_candidate.bundle` (requer S; contém `refs/heads/stone66` = C; `git bundle verify` "is okay") e `stone66_candidate.diff` (`--binary --full-index`, 7 caminhos, +3.128/−1).
- Reconstrução em outro clone limpo a partir de S + bundle (`06_reconstrucao/RECONSTRUCTION.txt`): HEAD = C, pai S, árvore `35b4861b…`, `Phase3` `493cf72a…`, `LatticeGauge` `33dd3eba…`, modos 100644, **sete arquivos byte-idênticos** à árvore de trabalho, **diff reconstruído byte-idêntico ao entregue**. Refs finais: local `main`, `stone66` = C; remoto `main` = `zenodo-v65` = S, **sem `stone66`**.

## 6. Não verificado / limites
- Assinatura ssh do commit não verificada (sem signers). CI remoto não acionado. QA1/Kimi não executados. Nenhuma avaliação de desempenho além dos tempos registrados. A igualdade de tipos da sonda é textual normalizada, não prova por igualdade de termos (como a fita adverte).
- Nenhum token ou credencial nas evidências; caminhos do sandbox aparecem nos logs.

## 7. Entregáveis
`ADENDO_66-A-C1.md`, `RELATORIO_66-L.md` (este, fora do pacote para evitar ciclo de hash), `STONE66L_evidence.zip` (60 arquivos + 12 diretórios; manifesto raiz 59/59 e aninhado em `03_controles`; CRC e manifestos conferidos em extração nova), `stone66_candidate.bundle`, `stone66_candidate.diff`. Bytes e SHA-256 na mensagem de entrega.

**HARD STOP** no objeto local. Sem push, PR, CI, tag, Release, DOI, Zenodo, QA1, Kimi ou Pedra 67.
