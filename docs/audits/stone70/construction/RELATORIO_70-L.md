# RELATÓRIO 70-L — Candidato local da Pedra 70

**Fitas:** 70-A-C1 (adendo documental, entregue à parte em `ADENDO_70-A-C1.md`) e 70-L (construção do candidato local). Transporte `Fita70L.zip`, SHA-256 `e67fb2cb9522d01a293095cd594ed3a32f03e3dd70ba94bfb5d995484e818856` (sem camada gzip), manifesto 19/19.
**Base:** S69 = `121378ea4a976be432efdc514d3e304ac1da7203` (árvore `1237a177…`, `Phase3` `f607813c…`, `LatticeGauge` `1905327d…`), em clone novo.
**Candidato:** **C = `c22c8c4918433dfe14a9fdd4b735efa0c32b30c9`**, pai único S69, árvore `2606bb3a0fec541cd77f3197f5800e15778f9ad1`, `Phase3` `7ede67af…`, `LatticeGauge` `148ff93d…`; branch **local** `stone70`.
**Instância construtora:** Claude Code. Coordenação científica: GPT Astra / Can. Coordenação humana: Jucelha Carvalho. Data (UTC): 2026-12-30, 13:10 → 13:50.

## 1. Resumo

O candidato promove ao projeto, sem alteração de código declarativo, os três módulos da viabilidade 70-A: `WilsonReflectedHilbert` (A–D: completamento real do quociente refletido, passo `T` autoadjunto e contrativo, projeção `PH`, `‖Tⁿ − PH‖ ≤ qⁿ`), `WilsonReflectedPlane` (E–F: densidade dos observáveis de plano, detector `T = PH ↔ …`, igualdade após um passo) e `WilsonSignCovarianceBridge` (G, só pontes: `Tn 1 X = Y`, leitura do detector em `JX` = covariância, consequências condicionais, anulação em `β = 0`). São **112 declarações**, cada uma com `#print axioms` no próprio módulo, todas em `{propext, Classical.choice, Quot.sound}`, 0 `sorryAx`. Os 70 nomes de testes da A ficam externos (`T70L_Tests.lean`), conforme a política da coordenação. O `lakefile.toml` ganha os três módulos.

| Controle | Resultado |
|---|---|
| `conferir70.py` modos `a`, `base`, `index`, `direct`, `sonda`, `pontes`, `clean`, `commit` | PASS / PASS / PASS / PASS / PASS / PASS / PASS / PASS |
| Patch `70L.patch` (SHA `b8317c63…`) aplicado uma vez pelo índice | árvore `2606bb3a…` prevista; `git diff --cached --full-index --binary S69` byte-idêntico ao patch; 4 caminhos 100644, +898/−1; 448 arquivos |
| Build dirigido (clone, base S69 pré-construída) | 3 Built / 1.436 Replayed, 0 erros, 0 avisos nos três novos, manifesto inalterado |
| Rebuild integral em segunda cópia nova (só o patch, sem `.olean` do projeto) | rc 0, 1.419 s, **169 Built / 0 Replayed**, 0 erros, `Build completed successfully`; 2.005 inspeções = 1.893 antigas (conjunto `(caminho, linha, nome, lista)` idêntico a `cert585.tsv`) + 112 novas (nomes e listas iguais às da A: 110 no trio, 2 em `{propext, Quot.sound}`); 114 blocos de aviso herdados, multiconjunto igual a `avisos585.json`, **0 avisos nos três novos**; manifesto `c376bbe9…` inalterado; log SHA-256 `1d7c02bdac3c5b3c52f907441dba20f2fc8a03f780e29fb3e25710f2592612b6` (2.813.015 B); `conferir70.py clean` PASS e leitura própria (`05_ferramentas/ler_limpo.py`) concordante |
| Externos sobre os módulos promovidos | `T70L_Tests` 0/0 (12 saídas de `#check`/`#synth`); `T70L_Sonda` 182/182, log **byte-idêntico** ao integrador da A; `T70L_Pontes` original compila, 6/6 no trio |
| Matriz de/para própria (independente do leitor) | 182/182 tipos, corpos e listas de axiomas iguais entre A e L; 112 promovidos, 70 externos; `03_INVENTARIO.tsv` 182/182 concordante |
| Commit | C = `c22c8c4918433dfe14a9fdd4b735efa0c32b30c9`, pai único S69, árvore `2606bb3a…`; autor e committer `Claude`, 2026-12-30T13:44:21Z; assinatura SSH **presente** (`gpgsig` no objeto; `%G?` = N, não autenticada pelo git local, sem `allowedSignersFile`); mensagem em inglês sobre o completamento de Hilbert e o detector, sem identificador de modelo fora do trailer padrão; `git diff --full-index --binary S69 C` **byte-idêntico** ao `70L.patch`; `conferir70.py commit` PASS; árvore de trabalho limpa |
| Bundle e reconstrução em terceira cópia | `stone70_candidate.bundle` (14.704 B) com `refs/heads/stone70` = C, exigindo S69; `git bundle verify` OK; **terceira cópia** (`clone --no-checkout` + `fetch` do bundle): SHA, árvore, pai, objeto bruto do commit e diff idênticos; checkout com 448 arquivos e os quatro caminhos iguais a `proposta/` |
| Remoto (só leitura, início e fim) | `main` = `zenodo-v69` = S69; Release `zenodo-v69` publicada com os quatro digests = `BASE69`; 0 ramos `stone70*`; 0 PRs; runs 585/584/583 success. Captura final (`00_custodia/remote_end.txt`) idêntica à inicial: nenhuma escrita remota. |

## 2. Etapa zero

- Transporte: SHA igual ao da mensagem; manifesto 19/19; `originais/Fita70A.zip`, `RELATORIO_70-A-VIABILIDADE.md` e `STONE70A_evidence.zip` byte-idênticos aos meus congelados (`00_custodia/originais_cmp.txt`).
- `conferir70.py a`: `PASS transport + A 19/19 + evidence 124/124; types/axioms 182/182; 112 promoted, 70 external`.
- Transporte A reextraído à parte: `base.py` PASS, `placas.py` PASS, `log.py base_lake_build.log` PASS (`00_custodia/controles_A_reexec.log`).
- Adendo 70-A-C1 escrito e entregue antes da construção; nenhuma divergência de identidade, mérito ou alvo; ressalvas documentais registradas.
- Clone novo em S69 (`00_custodia/clone.log`): HEAD, árvore, `Phase3` e `LatticeGauge` iguais às âncoras de 02; 445 caminhos conferidos contra `MANIFEST_v69.txt` (sha256, bytes, blob, modo; 1 executável); identidade do ambiente (`user.name Claude`, `gpg.format ssh`, chave de assinatura do ambiente, `commit.gpgsign true`). Sem `lake update`; só a cache de dependências (nove pins já conferidos na A, mesmo caminho).
- `conferir70.py base`: PASS.

## 3. Construção

1. Branch local `stone70` em S69; `git apply --index 70L.patch` (rc 0). Índice: `write-tree` = `2606bb3a…`; `git show :caminho` igual aos bytes de `proposta/` e da árvore de trabalho para os 4 caminhos; modos 100644; numstat 509/234/154 novos e 1/1 no `lakefile.toml`; diff do índice idêntico ao patch; `conferir70.py index` PASS.
2. Varredura dos três módulos: nenhum `sorry`, `admit`, `native_decide`, `set_option`, `axiom`, `#eval`, `#synth`, `#check`, `unsafe`, `implemented_by`, `extern`; só os `#print axioms` anexados. Diferença dos módulos para os fontes da A: cabeçalhos, três docstrings (`A2`, `PH_mem_range`, `sub_eq_zero_of_diag`, `norm_pow_T_sub_le_of_PH_eq`), imports e os `#print axioms`; **nenhuma prova, tipo, hipótese, ordem, instância ou nome** mudou (conferido por diff e pela matriz de/para: 182/182 corpos iguais).
3. Build dirigido em `clone/Phase3` a partir da base S69 pré-construída (artefatos da bancada A copiados; sonda de replay: 0 Built / 1.436 Replayed antes do patch): `lake build` dos três alvos, 254 s, rc 0, **3 Built**, 0 erros, 0 avisos nos novos, manifesto `c376bbe9…` inalterado; `conferir70.py direct` PASS; conferência própria: 112/112 certidões do log iguais à matriz da A (módulo e lista) (`04_matrizes/CERT_DIRIGIDO_vs_A.tsv`).
4. Externos (de `Phase3`, `lake env`, `--root` externo, `LEAN_PATH` da bancada + oleans externos): ver §1. Logs e `.olean` dos externos repetidos após o incidente de §6, byte-idênticos (`03_externos/rerun/`).
5. Rebuild integral em segunda cópia (`git archive` da árvore do índice, sem artefatos do projeto, só a cache de pins): 169 Built / 0 Replayed em 1.419 s, 0 erros, 2.005 certidões (1.893 antigas idênticas a `cert585.tsv`, 112 novas idênticas às da A), 114 blocos herdados, 0 avisos novos; `conferir70.py clean` PASS; leitura própria em `02_builds/` e `00_custodia/`. O analisador próprio inicial não contava certidões com lista vazia ("does not depend on any axioms"); corrigido (`ler_limpo.py`) e calibrado no log da base da A (1.893/0), antes do congelamento.
6. Contagens para a DOC (informativas): 169 módulos, 57.313 LF; regex do README: 3.514 (= 3.406 em S69 + 108; os 4 `noncomputable instance` não entram, como anotado em 02).

## 4. Pontes externas P1–P6 (validadas à mão; não promovidas)

| Ponte | Enunciado conferido | Prova lida |
|---|---|---|
| P1 `P1_range` | `(∃ y, PH y = u) ↔ ∃ c, u = c • ω` | ida por `PH_mem_range`, volta por `PH_smul_ω` |
| P2 `P2_diag` | para `g` plano, `⟪(T − PH) Jg, Jg⟫ = ∫ (Tn 1 g)·g − (∫ Tn 1 g)(∫ g)` | `inner_T_J_plane`, `inner_PH_J`, `integral_Tn` com `hg.measurable` |
| P3 `P3_memory` | se `T u ≠ PH u` e `k ≥ 1`: `0 < ‖Tᵏu − PH u‖ ≤ qᵏ ‖u − PH u‖` | `pow_T_eq_iff'` + `pow_T_PH` + `T_PH`; teto por `norm_pow_T_sub_PH_le` |
| P4 `P4_every_power` | `‖Tᵏ‖ = 1` para todo `k` | indução com `norm_T_apply_le`; cota inferior por `pow_T_ω`, `norm_ω` |
| P5 `P5_unit_X` | `‖J Xv‖ = 1` no regime de sinais, qualquer `β` admissível | `norm_J_sq_plane` + `R_sq` + `integral_const` |
| P6 `P6_sandwich` | `|cov| ≤ ‖T − PH‖ ≤ q` | `detector_X`, Cauchy–Schwarz (`abs_real_inner_le_norm`), `le_opNorm`, P5, `opNorm_pow_T_sub_PH_le 1` |

Compilaram como recebidas (rc 0, 0 erros, 0 avisos), sem reparo; `conferir70.py pontes` PASS. P6 **não** prova `cov ≠ 0`.

## 5. Congelamento

Ordem executada: todos os controles PASS → revisão do índice (`write-tree` = `2606bb3a…`) → `git commit -F` com a mensagem em `01_candidato/commit_message.txt` → `conferir70.py commit` PASS → bundle → reconstrução.

| Item | Valor |
|---|---|
| C | `c22c8c4918433dfe14a9fdd4b735efa0c32b30c9` |
| Pai | `121378ea4a976be432efdc514d3e304ac1da7203` (S69), único |
| Árvore / `Phase3` / `LatticeGauge` | `2606bb3a0fec541cd77f3197f5800e15778f9ad1` / `7ede67afa0eef5b472996beaee0431f068a00359` / `148ff93d86d35746bc763df8cf928c3387695fa5` |
| Caminhos | 3 novos 100644 (`WilsonReflectedHilbert.lean` +509, `WilsonReflectedPlane.lean` +234, `WilsonSignCovarianceBridge.lean` +154) e `Phase3/lakefile.toml` 1/1; 448 arquivos |
| Blobs novos | `ff2d6de2…`, `0a38bf3c…`, `e9027f88…`; `lakefile.toml` `19138ce1…` (iguais ao patch) |
| Assinatura | presente (SSH, chave do ambiente), **não autenticada** |
| `stone70_candidate.diff` | = `git diff --full-index --binary S69 C` = `70L.patch` (SHA `b8317c63…`), 64.340 B |
| `stone70_candidate.bundle` | 14.704 B, `refs/heads/stone70` → C, pré-requisito S69; verificado no clone e reconstruído na terceira cópia |
| Remoto | relido após o congelamento: inalterado |

## 6. Incidente registrado

Às ~13:24Z, num comando auxiliar de contagem (regex do README), executei por descuido `git stash -q` no clone, o que guardou temporariamente as quatro mudanças do índice e da árvore de trabalho. Às 13:25Z restaurei com `git stash pop --index` (rc 0, lista de stash vazia): `write-tree` voltou a `2606bb3a…`, os quatro caminhos voltaram a coincidir byte a byte com `proposta/` no índice e na árvore, o diff do índice voltou a ser idêntico ao patch e `conferir70.py index` passou de novo (`00_custodia/incident_stash.log`). O build dirigido (13:13–13:18) terminou antes do incidente; os externos da primeira rodada (13:18–13:25) usaram os `.olean` já construídos e terminaram em torno do incidente, por isso foram **repetidos integralmente** após a restauração, com logs e `.olean` byte-idênticos. O rebuild integral correu numa cópia exportada antes do incidente e não foi afetado. Nenhum objeto foi perdido; o stash foi descartado após o `pop`.

## 7. Entregáveis e HARD STOP

Cinco entregáveis: `ADENDO_70-A-C1.md`, `RELATORIO_70-L.md`, `STONE70L_evidence.zip`, `stone70_candidate.bundle`, `stone70_candidate.diff`; bytes e SHA-256 na mensagem. Evidência com adendo, diff e bundle idênticos, scripts, logs integrais, matrizes, refs, comandos, incidente e repetições; manifesto de cobertura exata sem autoinclusão, CRC e extração limpa. Sem `.olean`, caches, credenciais ou conversas.

**HARD STOP em C local, antes de QA1 e Kimi.** Sem push, PR, CI remoto, merge, tag, Release, DOI, Zenodo, consolidação, Pedra 71 ou novas provas de G.
