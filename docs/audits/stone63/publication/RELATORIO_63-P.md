# RELATÓRIO 63-P — integração científica da Pedra 63 na `main`

**Data:** 2026-12-15 (UTC). **Fita:** `00_FITA_63-P.md`, transporte `PEDRA63_PARA_FABLE_63-P.zip` (1.309.172 B,
SHA-256 `cdfc7be6fbff487388206fc3b6115298373e362fe1f5c19ea4d61a7548542c15`). **Autorização de Ju:** execução integral da 63-P.
**Resultado:** candidato C integrado por merge normal travado em C; CI do PR e CI de `main` verdes e conferidos integralmente.
**HARD STOP** na integração científica: sem 63-DOC-P, workflow, tag, Release, DOI, Zenodo ou Pedra 64.

## 1. Etapa Zero (sem escrita remota)
- **Transporte:** CRC sem erros; `SHA256SUMS.txt` 19/19, cobertura exata, sem auto-inclusão. **CUSTODIA.tsv 12/12** (bytes e
  SHA-256 recalculados; as duas erratas com os hashes observados pela coordenação). Manifestos internos: 63-L 66/66, QA1-63
  63/63 (CRC ok). Avulsos iguais aos internos: adendo, bundle e diff (L); parecer e duas matrizes (QA1). Originais preservados.
- **Leitura:** mesmo C em L, errata L, QA1, Kimi e errata Kimi; **dois PASS NO ESCOPO** (QA1, Kimi); precisões da
  `NOTA_COORDENACAO.md` lidas e respeitadas (nenhuma incorporada ao candidato). Nenhuma divergência de mérito, identidade ou veredito.
- **Estado remoto antes:** `main` = tag `zenodo-v62` = F `57893cf2…` (run 532, id 49529361760, success); 0 PRs abertos;
  sem `stone63` remota, sem tag/Release v63; 22 tags preservadas, incluindo `Zenodo-v60`. Regras de `main`: `deletion`,
  `non_fast_forward`, `pull_request` (só `merge`, resolução de threads exigida), `required_status_checks` (`build-phase3`, estrito).
  Endpoint de branch protection: 403 (limitação registrada; regras lidas por `rules/branches/main`). Último Release: `zenodo-v62`.
- **Reconstrução** (clone limpo em F; URLs sem credenciais): `git bundle verify` OK, `list-heads` = C; fetch do bundle →
  `FETCH_HEAD` = **C** `50dec45890f977c4d75d85f750292b76a330d63c`; pai único F; árvores `c29c4925…` / `f39cd2bf…` / `0029b3a1…`;
  `gpgsig` SSH presente (presença, não autenticação). `git diff --no-ext-diff F C` **byte-idêntico** ao anexo; +2.118/−1 em 6
  caminhos (5 módulos 100644 novos + 1 linha do `lakefile.toml` com os cinco globs ao fim); módulos = `sources/final` da L
  (844/302/267/539/165 linhas; 64/30/16/49/10 `#print axioms` = 169); 125 → 130 módulos; nenhum outro caminho alterado.
  Lean `v4.15.0`; manifesto `c376bbe9…`; 9 revisões fixadas. Sem `lake update` nem rebuild.
- **Pré-controle:** `python3 -I CONTROLE/conferir63.py pre` → PASS para o run 532 (125/0, 114, 509+3, 510 nomes), para o build
  limpo da 63-L (130/0, 114, 678, 678) e para o da QA1-63 (idem). As três saídas extras vêm do passo dedicado do workflow
  (“Kernel certificates”: `logPartition_eq_tsum_unrooted` e dois capstones repetidos).

## 2. Escritas (ordem da fita)
| Passo | Hora UTC | Valor |
|---|---|---|
| Reconfirmação | 18:29:06 | `main` = F; sem `stone63` remota |
| Push | 18:29 | só `C:refs/heads/stone63` (sem tags, HEAD ou outras refs); remota `stone63` = C |
| PR | 18:29:10 | **#53**, não-draft, `stone63` → `main`, título e corpo da fita; head C, base F |
| Run do PR | 18:29:15–18:42:18 | **533**, id `49615442491`, job `build-phase3` `152795990984`, success |
| Merge provisório testado | — | `cbd767e665c988ac3ce86a99d26356ffb2e1fb28`: pais F e C nessa ordem, árvore = C, diff C→provisório vazio; checkout do log = esse SHA |
| Reconfirmação | 18:44:06 | `main` = F; head do PR e branch = C; `mergeable_state` = clean; PR único; `build-phase3` success |
| Merge | 18:44:13 | `PUT /pulls/53/merge`, `merge_method=merge`, `sha=C` → **H = `45951349df8d6e239084e5d4dc4dae240a1c4d8f`** |
| Run de `main` | 18:44:16–18:54:38 | **534**, id `49618540328`, job `build-phase3` `152807117580`, success; checkout do log = H |

**Objeto H:** pais F e C nessa ordem; árvores iguais às de C (`c29c4925…`, `f39cd2bf…`, `0029b3a1…`); diff C→H vazio;
diff F→H byte-idêntico ao original. Refs depois: `main` = H, `stone63` = C preservada, `zenodo-v62` = F, `Zenodo-v60` intacta,
0 PRs abertos, nenhuma tag ou Release nova.

## 3. CI (dois jobs, logs brutos integrais do job `build-phase3`, com BOM, timestamps ISO e ANSI preservados)
| | Run 533 (PR) | Run 534 (`main`) |
|---|---|---|
| Log (bytes / SHA-256) | 240.894 / `ce2bc09b77b5c5c720188a59f4e6b6b5ddb94c04d3ae90f28944be19e934ade0` | 239.422 / `c6e8fa6644855665e14eeafd4961503a7dae2f5f85ef0f60e5fad7d692ee1562` |
| `conferir63.py ci` | **PASS 130/0; 114 blocos; 678+3 saídas, 679 nomes** | **PASS 130/0; 114 blocos; 678+3 saídas, 679 nomes** |
| Leitura própria | Built 130 / Replayed 0 / 0 erros; manifesto OK ×2 (`c376bbe9…`); 9 pins; Lean 4.15.0; 681 saídas; 114 avisos `LatticeGauge/`, 0 nos cinco módulos | idem |
| `sorryAx` | só no eco do script do workflow (“no sorryAx”) | idem |
| 16 principais | tripla (controle) | tripla (controle) |
`mapa.tsv` e `avisos.json` de ANALISE_PR e ANALISE_MAIN **byte-idênticos**. Nenhum relaxamento do verificador.

## 4. Limites e atribuições (nota de coordenação)
Integração do mesmo candidato auditado; nenhum resultado externo (testes do construtor, da QA1 ou observações do Kimi) foi
incorporado. O YAML de formalização é o da v62. Alcance: limite escalar único de `c_L(k)` para cada `k ≥ 1`, regime
`0 ≤ β ≤ 1/40000`, `|χ| ≤ 1`, espaçamento fixo; sem estado de Gibbs infinito, unicidade, gap, contínuo ou resgate do predicado.
A assinatura SSH de C não foi autenticada (presença registrada). API de proteção de branch: 403 (evidência equivalente: `rules`).

## 5. Entregáveis
| Arquivo | Bytes | SHA-256 |
|---|---:|---|
| `STONE63P_evidence.zip` (38 arquivos + manifesto 38/38 sem auto-inclusão; 52 entradas) | 149.034 | `e7cf23010bc528adaee66996f8439ed86011350d5b5ba11bc86a6140c6a0f0f3` |
| `RELATORIO_63-P.md` | (este arquivo) | — |

HARD STOP.
