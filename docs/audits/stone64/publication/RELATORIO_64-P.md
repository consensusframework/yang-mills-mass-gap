# RELATÓRIO 64-P — Integração científica da Pedra 64

Data (UTC): 2026-12-16 (Etapa Zero 20:18–20:20Z; C2 selada 20:20:55Z; push 20:21:13Z; PR 20:21:18Z; run 539 20:21–20:35Z; merge 20:36:57Z;
run 540 20:37–20:51Z). Executor: Claude Fable 5.1 (Claude Code), construtor da 64-L. Fita: `00_FITA_64-P.md` do transporte
`PEDRA64_PARA_FABLE_64-P.zip` (739.628 B, SHA-256 `2a8abc185d95ccb33536bf01e2a16a801ba600c8695884fd4f336253c9db14f7`; CRC limpo; manifesto 23/23,
cobertura exata, sem autoinclusão).

| Objeto | Valor |
|---|---|
| S (pai único, `main` esperada) | `509d79a3b75317bcdf9a197994815d8401d08571` |
| C (candidato auditado, head de `stone64`) | `5c3ac0a7b9845ae575121fe7ce633053c8462c09` |
| Merge provisório do PR (`refs/pull/56/merge`) | `359e024f77f499ce91c7ebbb7bf38d0295e835c4` |
| **H (merge em `main`)** | **`57fb42602ba73ccb425b14e36aca25566dec8bf1`** |

**Resultado: a Pedra 64 está integrada em `main` pelo objeto exato C, com o CI do PR e o CI de `main` verdes e conferidos integralmente.**
HARD STOP na integração científica: sem 64-DOC-P, alteração de workflow, tag, Release, DOI, Zenodo ou Pedra 65. **D-1 não aplicado** (pendente).

## 1. Etapa Zero (executado)

- Custódia: 14/14 linhas de `CUSTODIA.tsv` com bytes e SHA-256 recalculados; os quatro complementos ("observado pela coordenação") também conferem.
  Cópias da construção idênticas aos meus originais (adendo A-C1, errata L-C1, relatório L, ZIP L, bundle, diff). Manifestos internos:
  `STONE64L_evidence.zip` 68/68, `QA1_64_evidence.zip` 73/73, `QA1_64_A1_evidence.zip` 28/28, todos com cobertura exata; cópias internas
  conferidas (ZIP L: adendo, bundle e diff; QA1: relatório, duas matrizes, `diff_reconstruido.patch` byte-idêntico ao diff do candidato; A1: adendo).
- Peças lidas: A-C1, L, L-C1, **64-QA1** (PASS NO ESCOPO, 0 bloqueantes, D-1 a D-4, L-1 a L-3), **64-QA1-A1** (veredito mantido; cinco
  precisões confirmadas), **64-K-ADV** (PASS NO ESCOPO nos seis eixos) e **64-K-ADV-C1** (veredito MANTIDO). Todos sobre o mesmo C.
- Controles da coordenação (lidos antes de executar; Python 3.13; raiz extraída): `python3 -B CONTROLE/conferir_a1.py` **PASS** (fontes 5/5; logs
  brutos 0/5 e normalizados 5/5 como prefixo; 50 repetições; 56+16 e 2+4 externos) — confirma a precisão da nota §2 sobre o "prefixo";
  `python3 -B CONTROLE/conferir64.py pre` **PASS** nos três logs: CI 538 v63 130/0, 114 blocos, 678+3 saídas, 679 nomes; 64-L 135/0, 114, 853;
  QA1-64 135/0, 114, 853. Origem das três saídas extras confirmada no passo "Kernel certificates" do workflow (`#print axioms` dos três
  capstones v49/v50/v51).
- **64-L-C2** executada e selada antes de qualquer escrita (§2).
- Clone limpo e isolado em S; remoto (leitura, 20:19–20:20Z): `main` = S; 0 PRs; nenhuma ref `stone64*`; PR #55 merged em S; run 538
  (ID 49789696813) push em S, `success`; ruleset **22341147** ativo em `~DEFAULT_BRANCH` com `deletion`, `non_fast_forward`, `pull_request`
  (métodos permitidos: só `merge`; 0 aprovações exigidas; resolução de threads exigida) e `required_status_checks` (`build-phase3`, política
  estrita); a API de proteção de branch respondeu 403 (limitação registrada; evidência equivalente: `rules/branches/main` e o ruleset).
  **Tag `zenodo-v63` agora existe e resolve a S; a Release `zenodo-v63` foi publicada por Ju às 20:17:27Z com alvo S** — compatível com S;
  nada alterado na v63; todas as refs históricas preservadas (19 tags, inclusive `Zenodo-v60`). Nenhuma tag/Release v64.
- Reconstrução: `git bundle verify` OK, `list-heads` = `refs/heads/stone64` → C; `fetch` do bundle para `FETCH_HEAD` = C; pai único S; árvores raiz
  `2f521175…`, `Phase3` `f20112d9…`, `LatticeGauge` `eb9e5128…`; seis caminhos (5 A 100644 + 1 M), +1.797/−1; assinatura SSH presente, não autenticada;
  `git diff --no-ext-diff --no-color --no-textconv S C` byte-idêntico ao anexo; cinco módulos e `lakefile.toml` byte-idênticos a `producao/` da L;
  nenhum caminho alterado fora dos seis; 135 módulos; toolchain 4.15.0; manifesto `c376bbe9…`; 9 pins. Sem `lake update` nem rebuild local.

## 2. 64-L-C2 (documental, antes do push)

Confirmada a questão da coordenação: o parêntese da linha 38 da `ERRATA_64-L-C1.md` ("a imagem de `s` pode ter menos elementos que `s` se a
translação identificar ligações") está errado — `τᵥ(z,i) = (z+v,i)` é bijeção de `ZLink` (inversa `τ₋ᵥ`), logo `|τᵥ(s)| = |s|`; quem pode identificar
ligações é a redução periódica `qLink`, não a translação inteira. O lema fornece um suporte válido transladado por `+v`, sem minimalidade nem igualdade
de cardinalidades. Referência aos controles retificada (`testes/T64L_Extra.lean`, namespace `Check64L_Extra`); `estado/patch_test.txt` registrado
como registro do autor não entregue. Correção puramente descritiva; D-1 permanece pendente.
**`ERRATA_64-L-C2.md`: 4.125 B, SHA-256 `a9a44b640c657bc52c2e0c137eacb761b727740b6e151dccec8b05ac881edbd1`, fechada às 20:20:55Z** (precede o push das 20:21:13Z).

## 3. Escritas (autorizadas por Ju; §2 da fita)

| Passo | Valor |
|---|---|
| Reconfirmação | `main` = S; 0 refs `stone64*`; 0 PRs; `FETCH_HEAD` = C |
| Push | `git -c push.followTags=false push --no-follow-tags origin C:refs/heads/stone64` → `[new branch]`; remoto `stone64` = C; sem tags, HEAD ou outras refs |
| PR | **#56**, não-draft, `stone64` → `main`, título "Stone 64: infinite-volume limits for bounded local observables", corpo = `PR_BODY.md`; head C, base S |
| Run do PR | **539** (ID `49895829692`, evento `pull_request`, job `build-phase3` ID `153768719614`, 20:21:26–20:35:44Z, `success`) |
| Objeto testado | checkout `refs/remotes/pull/56/merge` = `359e024f…`: pais **S, C nessa ordem**, árvores = C, diff C→provisório vazio (conferido por `fetch` de `refs/pull/56/merge`) |
| Pré-merge | `main` = S; head do PR = branch = C; PR único e aberto; `mergeable: true`, `mergeable_state: clean`; check `build-phase3` success em C; sem bypass |
| Merge | `PUT pulls/56/merge`, `merge_method=merge`, **`sha = C`** → **H = `57fb42602ba73ccb425b14e36aca25566dec8bf1`**, `merged_at` 20:36:57Z |
| Verificação de H | pais S e C nessa ordem; árvores = C; diff C→H vazio; diff S→H byte-idêntico ao diff do candidato |
| Run de `main` | **540** (ID `49899018429`, evento `push`, job `build-phase3` ID `153780380830`, 20:37:02–20:51:07Z, `success`), checkout do próprio H |
| Refs finais | `main` = H; `stone64` = C preservada; `zenodo-v63` = S; `Zenodo-v60` e demais 16 tags intactas; 0 PRs abertos; PR #56 merged |

## 4. Os dois jobs de CI (logs brutos integrais do único job `build-phase3`, baixados pela API; prefixo de timestamp ISO UTC e ANSI aceitos pelo leitor)

| | Run 539 (PR) | Run 540 (`main`) |
|---|---|---|
| Log | 276.272 B, SHA-256 `8a27db77d3bb82458d1e6aa2486905b17edf8783883a9b6731587b15c019fba8` | 274.307 B, SHA-256 `96510cdd9d247e54680f1d23358bdd08dc8b76408f046c9bbdddf0be59f18902` |
| Checkout (`git log -1 --format=%H`) | `359e024f77f499ce91c7ebbb7bf38d0295e835c4` | `57fb42602ba73ccb425b14e36aca25566dec8bf1` |
| `conferir64.py ci` | **PASS 135/0; 114 blocos; 853+3 saídas, 854 nomes** | **PASS 135/0; 114 blocos; 853+3 saídas, 854 nomes** |
| Leitura própria | 135 Built distintos, 0 Replayed de projeto, manifesto OK ×2, 856 saídas, `Build completed successfully.`, 0 avisos nos cinco módulos | idem |
| `mapa.tsv` / `avisos.json` | byte-idênticos entre os dois jobs (854 linhas; 114 blocos) | idem |

As ocorrências de `error:` e `sorryAx` nos logs são apenas ecos do script do passo "Kernel certificates" (`echo "::error::…"`, `if grep -q sorryAx …`)
e a linha final "All three capstone certificates equal [propext,Classical.choice,Quot.sound]; no sorryAx."; nenhuma é saída do Lean. As 9 revisões
fixadas aparecem nos dois logs e coincidem com o manifesto `c376bbe9…` (duas confirmações OK por job). Os 21 resultados principais atuais (YAML
da v63, anterior à consolidação da 64) saem com a tripla. Cada saída coincide por nome e conjunto com `referencia64.json`, inclusive os 17 conjuntos
vazios; nenhum `sorryAx` nem axioma fora do trio.

## 5. Limitações e atribuições

- Nenhuma execução Lean nesta rodada; os logs de CI são os das execuções do GitHub Actions sobre o merge provisório e sobre H. A leitura é
  minha, com o leitor da coordenação e a minha própria contagem.
- API de proteção de branch: 403; usei `rules/branches/main` e o ruleset 22341147 (leitura), que exigem só PR + `build-phase3`; o merge foi
  feito pelo método permitido, sem bypass.
- Assinatura SSH de C: presente, não autenticada (sem `allowedSignersFile`).
- Pareceres: QA1 (não cega, mesma família de modelo, com Lean), A1, Kimi (leitura adversarial, sem Lean) e C1 são dos respectivos autores; a nota
  da coordenação é dela; os veredictos foram lidos, não refeitos. A precisão sobre o "prefixo" dos logs (nota §2) é da coordenação e foi
  confirmada pelo `conferir_a1.py`.
- A publicação da v63 é registrada pelo que a API mostrou (Release não-draft publicada às 20:17:27Z, tag → S); sem confirmação do Zenodo.
- **D-1 (docstring de `IsLocal.Tf` com `−v`) permanece pendente**; a coordenação propõe um passo editorial isolado posterior. Nada foi aplicado.

## 6. Entregas

`ERRATA_64-L-C2.md` e `RELATORIO_64-P.md` avulsos (fora do ZIP; cópia da C2 dentro, com os dados da sua precedência), `STONE64P_evidence.zip`
(bytes e SHA-256 na mensagem de entrega; manifesto raiz com cobertura exata, n−1 entradas). Originais preservados.
**HARD STOP.** Próxima decisão: Ju e coordenação (passo editorial D-1, 64-DOC-P).
