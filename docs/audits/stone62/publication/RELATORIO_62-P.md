# RELATÓRIO 62-P — Integração da Pedra 62 na `main`

Instância construtora da 62-L (Claude Fable 5.1, Claude Code, sessão `session_01SoPXJpDY3ddGcqWiSeimbQ`). Data (UTC): 2026-12-14. Executado na ordem do transporte: C2 documental → Etapa Zero → pré-controles → push da única branch → PR → CI da PR inspecionado → merge normal travado em C → CI de `main` inspecionado → entrega. **Resultado: integração concluída; CI de `main` verde e conferido integralmente.** Sem edição de arquivo rastreado, alteração de workflow, novo commit além do merge, tag, Release, Zenodo, consolidação documental, J2 ou Pedra 63.

## 0. Recepção, custódia e C2

- Transporte `PEDRA62_PARA_FABLE_62-P.zip`: 923.672 B, `161dd37e8d626b393575e917c8158815757549bf0932f4905e3a80f31b50f513`; CRC OK; caminhos seguros; `SHA256SUMS.txt` **23/23**, sem auto-inclusão; `CUSTODIA.tsv` conferido. ZIPs internos: `STONE62L_evidence.zip` 41/41 e `QA1_62_evidence.zip` 53/53 (CRC OK). Bundle e diff de `CONSTRUCAO/` byte-idênticos às cópias internas da 62-L; parecer e matrizes da QA1 idênticos aos exemplares do ZIP da QA1. Nenhum script de pacote de evidências foi executado; os dois scripts de `CONTROLE/` foram lidos antes do uso e rodados com `python3 -I` fora da árvore. Hashes recalculados aqui; os dos revisores constam de `CUSTODIA.tsv` como fornecidos pela coordenação (a C1 de Kimi foi medida na coordenação).
- Leitura conjunta: 62-L, recuperação, C1; QA1 e A1 (**PASS NO ESCOPO**, D-1 encerrada, D-2/D-3 como limites documentais); Kimi e C1 (**PASS NO ESCOPO** mantido; prevalece a precisão de §2.1: o módulo não reivindica otimalidade). Os dois documentos de `COORDENACAO/` tratados como verificações posteriores.
- **C2 executada**: `ERRATA_62-L-C2.md` (4.423 B, `d684aa2b3a8816e01a7f66b71ab6aa1d2ace38784bbf28d4b5022af999ce05ac`), com as duas substituições (negação ≠ inversão em `ℤˣ`; nenhum dos testes T2a–T2d discrimina comprimento, S3 é da QA1), referências verificadas nos fontes dos dois ZIPs, impacto só de redação, sem mudança de veredito. Originais e material dos revisores preservados.

## 1. Etapa Zero (clone limpo, antes de qualquer escrita)

- Clone novo de `https://github.com/consensusframework/yang-mills-mass-gap.git` (URLs de leitura e push conferidas, sem credenciais expostas). `main` = `zenodo-v61` = `ecc2e892f86ee37575785ac92c654ff510534381` (pais `fea349be…` + `4bb43bdc…`, raiz `e24d1d43…`, `Phase3/` `f7e04518…`, `LatticeGauge/` `0470c487…`); manifesto `c376bbe9…1227`; 267 arquivos; `Zenodo-v60` (`3c91be1c…`) e as demais tags intactas; **nenhuma** branch remota `stone62`; **0** PRs abertos; último CI: run 526 (`main`, success). Releases: a mais recente `zenodo-v61`; nenhuma v62. Snapshot completo de refs em `git/ls_remote_before.txt`.
- **Regras** (`GET /rules/branches/main`): ruleset 22341147 — proibição de deleção e de non-fast-forward; PR obrigatório com método **merge** apenas, 0 aprovações, resolução de threads obrigatória; status check obrigatório `build-phase3` (política estrita). `GET /branches/main/protection` respondeu **403** ("Resource not accessible by integration"): limitação da credencial, registrada; as regras acima e a evidência observável do PR foram usadas, nada contornado.
- **Reconstrução**: `git bundle verify` OK; `list-heads` = `c262bfc3… refs/heads/stone62`; importado para `FETCH_HEAD` em cópia separada: commit `c262bfc335b157b3318ef1764905b427bedb8d54`, pai único `ecc2e892…`, árvores `ae040ff8…` / `0c19bd13…` / `4234b50e…`; `gpgsig` presente (presença, não autenticação); diff base→C **+976/−1**, três módulos novos `100644` (222/479/274 linhas, blobs `99142836…`/`5ef6516c…`/`6b04549c…`) e uma linha substituída em `Phase3/lakefile.toml`; `git diff` recomputado **byte-idêntico** ao anexo (`0347bedd…8630`); fontes iguais aos internos do ZIP (SHA-256 por módulo); 122 → 125 módulos; demais caminhos idênticos; `lean-toolchain` 4.15.0; manifesto inalterado; sem `lake update`.
- **Pré-controle (02_FITA_62-CI_LOCAL)**: `formalization.yaml` congelado `e84c646b…7fc6`, seus 13 `main_results` = `resultados_v61.txt` (13/13); `lean-ci.yml` `6b1e5db8…724d` com o passo dedicado para os três nomes. Logs de referência: `v61.log` (run 524, do pacote 61-P 24/24) `74ca3c30…`, `qa.log` `448b494f…`, `L.log` `263c8ed5…`. `conferir_certidoes_62.py`: v61 433 + 3 = 436 saídas / 434 nomes; QA1 e L 509/509 (2 vazios, 1 `[propext]`, 18 pares, 488 triplas). `comparar_mapas.py`: 433 nomes da base preservados, L = QA1, 12/13 locais. Índice `nomes_62.tsv` conferido contra as 76 linhas `#print axioms` dos três módulos do candidato (0 divergências). Analisador próprio (`tools/analyze_ci_log.py`): v61, QA1 e L com **114 blocos de aviso / 113 pares**, multiconjunto idêntico (digest `d96e9dcf…`), 0 nos módulos novos.

## 2. Integração

| Passo | Resultado |
|---|---|
| Reconfirmação pré-push | `main` = base; sem `stone62` remota |
| Push | `git push origin refs/heads/stone62:refs/heads/stone62` (refspec explícito, sem tags): `* [new branch]`; remoto `stone62` = **C** |
| PR | **#50**, não-draft, `stone62 → main`, 1 commit, 4 arquivos, +976/−1; título da fita; corpo em inglês com as precisões da §4 (sem anexos de auditoria) |
| Merge provisório | `3be6a2d33f56ff7a91110a5aa1affbd417417913`, pais `ecc2e892…` + `c262bfc3…` nessa ordem, árvore = C, diff C→provisório vazio |
| Run da PR | **run 527**, id `49352593257`, `pull_request`, head `c262bfc3…`, 17:49:55Z → 17:59:38Z, checkout `refs/pull/50/merge` = `3be6a2d3…` (`HEAD is now at 3be6a2d`); job `build-phase3` id `151877653783`, **success**, 11 passos verdes |
| Pré-merge | `main` = base, head = C, `mergeable_state: clean`, 1 PR aberto, 0 threads, check `build-phase3` success no head |
| Merge | `PUT /pulls/50/merge`, `merge_method=merge`, `sha=c262bfc3…` → **`43fc31fc1cc5581f21deeeb0035625d92eed9bb6`**, `merged: true`, 18:01:02Z; sem auto-merge, squash, rebase, force, bypass ou remoção de branch |
| Objeto de merge | pais `ecc2e892…` + `c262bfc3…` nessa ordem; árvores `ae040ff8…` / `0c19bd13…` / `4234b50e…` = C; diff C→merge **vazio**; diff base→merge = os 4 caminhos, SHA-256 do diff = `0347bedd…8630` |
| Run de `main` | **run 528**, id `49354901919`, `push`, head `43fc31fc…`, 18:01:05Z → 18:11:38Z, checkout do próprio merge; job `build-phase3` id `151885926975`, **success** |
| Refs finais | `main` = `43fc31fc…`; `stone62` = C (preservada); `zenodo-v61` = `ecc2e892…`; `Zenodo-v60` intacta; delta de refs = só `main`, `stone62`, `refs/pull/50/head`; 0 PRs abertos; nenhuma tag/Release nova |

## 3. Verificação dos dois jobs (logs integrais, com timestamps, sem segredos)

| Medida | run 527 (PR) | run 528 (`main`) |
|---|---|---|
| Log | `ci/run527_job151877653783.log`, 207.655 B, `b1a216ad…4b3a` | `ci/run528_job151885926975.log`, 211.880 B, `9fbe20dd…c372` |
| Toolchain | `leanprover--lean4---v4.15.0` instalado | idem |
| Manifesto | `c376bbe9…1227` antes; `lake-manifest.json: OK` após resolução e após build; `git diff --exit-code` OK; 9 revisões lidas do manifesto | idem |
| Projeto | **125 Built únicos / 0 Replayed**, 0 erros | idem |
| Dependências | 9 Built (`Cache`/`cache`, Mathlib pelo cache oficial), 0 Replayed | idem |
| `#print axioms` | **512 saídas / 510 nomes** (509 do build + 3 do passo dedicado; repetições: `abs_gibbsCovariance…` e `abs_gibbsExpectation_sub_activityRestricted…`) | idem |
| Axiomas | 2 vazios, 1 `[propext]`, 18 pares, 489 triplas; todos ⊆ {propext, Classical.choice, Quot.sound}; **0 `sorryAx`** | idem |
| 13 principais | 13/13 com a tripla; passo dedicado: "All three capstone certificates equal …; no sorryAx" | idem |
| Mapas | `pr.tsv`: 510/510 iguais à referência (QA1 = L + `logPartition…`) | `main.tsv` **byte-idêntico** a `pr.tsv` |
| Avisos | **114 blocos / 113 pares**, multiconjunto idêntico à baseline (QA1-62 = L = v61 CI, digest `d96e9dcf…`), **0 nos três módulos novos** | idem |
| "error" | só comandos ecoados do passo dedicado (`::error::`/`exit 1`); 0 erros reais | idem |

Normalização apenas em memória (timestamps e ANSI) para a análise; os logs brutos estão preservados. Contagens do projeto (125 / 41.783 / 2.026 / 509) e das declarações novas (82 / 77 / 76) conforme a 62-L, não recontadas aqui.

## 4. Precisões mantidas (para o registro)

Conforme §4 da fita: periodicidade e um único prefator forçam o anulamento por resíduo; `HasLatticeMassGap` equivale a `m > 0` e ao anulamento das correlações quantificadas, sem redefinição; sinais uniformes a β = 0, N ≥ 2: variância 1, obstrução àquele predicado nessa instância, não conclusão física; cota `3·e^{48/113}·e^{−(k−1)/2}` uniforme em N, x, k no domínio `1 ≤ k`, `2k ≤ N`, sem otimalidade, convergência entre volumes, loops gerais ou contínuo; J2 fora da 62. 62-L, recuperação, C1 e C2 permanecem separadas; a C2 é atribuível ao construtor porque este a emitiu.

## 5. Entregáveis

Bytes e SHA-256 na mensagem de entrega e em `SHA256SUMS_entrega.txt`, fora dos próprios arquivos.
- `ERRATA_62-L-C2.md`; `RELATORIO_62-P.md` (este); `STONE62P_evidence.zip` (custódia, reconstrução Git, refs e objetos, estado GitHub e regras, PR, logs integrais dos dois jobs, análises e mapas, controles, ferramentas e comandos; manifesto interno com cobertura exata sem auto-inclusão, CRC e leitura testados).

Nada ficou por executar nesta fita. **HARD STOP** no CI conferido da `main`: nenhuma 62-DOC-P, alteração de workflow, tag, Release, DOI, Zenodo, J2 ou Pedra 63.
