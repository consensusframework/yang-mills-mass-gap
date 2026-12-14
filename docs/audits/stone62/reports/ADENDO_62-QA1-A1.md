# ADENDO 62-QA1-A1 — exame do `RELATORIO_62-L.md` e precisões ao parecer 62-QA1

Data (UTC): 2026-12-14. Auditor: Claude, modelo configurado `claude-fable-5-2`, sessão `session_01KpRqfAYRvBbhSFLQNwVLmV` — a mesma instância que emitiu a 62-QA1. Candidato `c262bfc335b157b3318ef1764905b427bedb8d54`, pai único `ecc2e892f86ee37575785ac92c654ff510534381`.

Refere-se ao `RELATORIO_62-QA1.md` (16.451 B, `fb359b8cdf470d151ee944c7a94568d9593e5777143b8e3c152b4d121c3c3bce`) e ao `QA1_62_evidence.zip` (100.259 B, `a7bd100eadf439b9c2605de280a8a29e811bd88c2134fa110038f3ccbec1d115`). Ambos permanecem como estão; este adendo é arquivo separado e não entra no ZIP.

Adendo documental. Não executei Lean, não refiz o build e não toquei no candidato. Só reli registros que já tinha (fontes, matrizes e logs do ZIP do construtor, meus logs) e reanalisei os logs do construtor com o script de avisos que já está no meu pacote.

## 0. Resultado

| Item | Estado |
|---|---|
| D-1 (relatório 62-L ausente) | **ENCERRADA** — bytes conferidos, texto lido por inteiro e confrontado |
| D-2 (extrato com 18 de 19 assinaturas) | **mantida** como imprecisão do material do construtor; não bloqueia |
| D-3 (parâmetro 1 nos testes T2c/T2d) | **mantida** como limite dos testes do construtor; não bloqueia |
| Correções ao meu próprio parecer | **duas** (C-1 e C-2, §3) |
| Divergência de mérito | **nenhuma** |
| Veredito documental | **PASS, com cinco precisões recomendadas ao autor da 62-L** |
| Veredito global | **PASS NO ESCOPO**, sem pendência documental aberta; limitações anteriores mantidas |

## 1. D-1 — identidade dos bytes e exatidão do relato

**Identidade dos bytes.** Transporte `PEDRA62_PARA_QA1_A1.zip`: 7.688 B, `722462a324e4295685b231ee0609aabb152f7dd10b9303ffd8c1a7d26f02cb83`, CRC OK; `SHA256SUMS.txt` 2/2. `RELATORIO_62-L.md` recebido em bytes: 10.687 B, `d25ce0d7048f7188a55ae13dab5c03b1009ebaf5c155d4c99e6f1bd57ea3a578` — igual à referência. Isso estabelece que li o arquivo de referência; não diz nada sobre o que ele afirma.

**Exatidão do relato.** Li as sete seções. O que confrontei e com quê:

| Afirmação da 62-L | Confrontada com | Resultado |
|---|---|---|
| §1 base, tag, `Phase3/`, manifesto, 9/9, toolchain | meu clone, leitura do remoto, `evidence/environment.txt`, `etapa_zero.txt` | confere |
| §1 anexos da 62-A (bytes, hashes, 21 entradas, 17/17) | transporte da 62-QA1 e ZIP de viabilidade | confere (21 entradas = 18 arquivos + 3 diretórios) |
| §2 tabela dos três módulos (linhas, 12/41/29, regex 12/41/24, comandos 12/35/29, SHA-256, blobs) | fontes do candidato, meu inventário | confere |
| §2 total 82 / 77 / 76 e tipos | minha matriz de declarações | confere |
| §2 conteúdo de P, W, G e extensão | leitura dos módulos e meus testes S1–S4 | confere, salvo P-1 |
| §3 testes: 10 erros na tentativa 1, 10 certidões na final | `logs/tests_attempt1..3.log`, minha reexecução | confere |
| §3 build dirigido: avisos 6, depois 3, depois 0 | `logs/build_directed_attempt1..3.log` | confere |
| §3 rebuild limpo final: hash, horários, 125/0, 1.332, 509 = 507 + 2 (`c3`, `cd`), 55/18/1/2, 165, 114 = baseline, 4.599 | `logs/build_full_clean.log`, meu rebuild | confere |
| §4 contagens README | minha contagem | confere |
| §5 commit, pai, árvores, bundle, diff | minha reconstrução | confere |
| §5 "ref remota não existe antes nem depois; branch só local" | `remote_before/after.txt`, minha leitura do remoto | confere — a redação já separa local de remoto, como pedia a errata da 61 |
| §6 conteúdo do ZIP (49 = 42 + 7; 41/41) | minha verificação de custódia | confere |

**Não confrontável com o que tenho** (não é indício de erro; faltam as peças):
- o transporte `PEDRA62_PARA_FABLE_62-L.zip` (39.226 B, `1906f916…a8f8`) — só tenho a lista interna 3/3 dele;
- "0 PRs abertos" — consta só como texto em `etapa_zero.txt`;
- a reconstrução do bundle "em checkout separado" pelo construtor (§5) — o ZIP não traz arquivo de saída dessa verificação, ao contrário do pacote da 61 (`bundle_verify.txt`, `bundle_reconstruct.txt`). Eu reconstruí o bundle por conta própria e o resultado é o mesmo, mas isso é evidência minha, não dele.

Conclusão: o relato é exato na substância. D-1 encerrada.

## 2. Precisões recomendadas ao autor da 62-L

São apontamentos para o construtor decidir; não emito errata em nome dele.

- **P-1 — §2 W e §7, alcance de "nada instalado globalmente".** As **cinco** instâncias de espaço mensurável e mensurabilidade de ℤˣ são `scoped` (linhas 59–64 de `SignWitness.lean`). A instância `instIsProbabilityMeasureSignLaw` (linha 70) é **global**. O próprio total do §2 registra "1 `instance`, 5 `scoped instance`", então as contagens estão certas; a frase é que diz mais do que deve. Redação precisa: nenhuma instância *sobre ℤˣ* é instalada globalmente; a de probabilidade, específica de `signLaw`, é global. Origem: leitura do fonte e meu teste `s2b_scope` (QA1).
- **P-2 — §3, "19 `#check @` … (`evidence/signatures_checked.txt`)" (D-2).** O log completo `tests_attempt3.log` tem 19 saídas; o extrato tem 18. Falta `not_hasLatticeMassGap_signs_four`, que o Lean imprime sem `@` inicial. A verificação das 19 foi feita; o arquivo citado como suporte não as contém todas. Origem: fita 62-QA1 e minha contagem.
- **P-3 — §3 T2, "`WalkBarrierSeparated … 1`" (D-3).** O relato é fiel: diz parâmetro 1. O que falta é o aviso de que esse parâmetro vale para quaisquer duas regiões e, portanto, T2 confere a aplicação do teorema na meia-volta com borda atravessada, mas não discrimina comprimento de caminhada. Origem: meu teste `S3_n1_trivial` (QA1) — não é teste do construtor.
- **P-4 — §3, higiene "0 … nos fontes".** Vale para o código. Literalmente, `sorry` e `native_decide` aparecem uma vez em cada módulo, na linha "Hygiene:" do cabeçalho, em comentário.
- **P-5 — §5, reconstrução do bundle.** Seria útil anexar a saída da verificação, como na 61.

Os testes S1–S4 e as observações O-1 a O-5 do meu parecer são da QA1. A 62-L não os menciona nem poderia; nada ali deve ser lido como teste do construtor.

## 3. Correções ao meu parecer 62-QA1

**C-1 — §6, "os logs das tentativas 1 e 2 … fecham com as mesmas contagens".** A frase está imprecisa, e o erro é meu: eu só havia comparado módulos, erros e saídas de axiomas. Reanalisando os três logs do construtor:

| Execução do construtor | SHA-256 (início) | Built / Replayed | Erros | Saídas de axiomas | Avisos do projeto | Novos vs baseline |
|---|---|---|---|---|---|---|
| `build_full_clean_attempt1.log` | `a93199de…` | 125 / 0 | 0 | 509 | **120** | **6** |
| `build_full_clean_attempt2.log` | `cf6db800…` | 125 / 0 | 0 | 509 | **117** | **3** |
| `build_full_clean.log` (final) | `263c8ed5…` | 125 / 0 | 0 | 509 | **114** | **0** |

Confirmo os números da coordenação. Os avisos a mais são todos "automatically included section variable(s) unused", nos três módulos novos. As tentativas 1 e 2 compilaram **versões anteriores dos fontes**, não o candidato; só a execução final corresponde ao candidato e só ela iguala a baseline. A leitura correta do meu §6 é: as três execuções coincidem em 125/0, zero erros e 509 saídas; **não** coincidem nos avisos. Isso é coerente com o §3 da 62-L (6, depois 3, depois 0). Meu rebuild próprio, sobre o candidato, deu 114 e 0 novos.

No mesmo §6: a **saída do Lean** do teste reexecutado é idêntica a `tests_attempt3.log`; o meu arquivo de log tem uma linha a mais, `exit=0`, acrescentada pelo meu roteiro.

**C-2 — O-4, "o módulo já declara que a perda de uma unidade não é ótima".** Redação incorreta minha. A linha 36 de `ShiftedSquareSeparation.lean` diz "it is NOT claimed optimal": o módulo **não reivindica** otimalidade; não afirma nem demonstra que o parâmetro seja subótimo. O que os meus testes estabelecem, e só isso:
- em k = 1, o parâmetro 1 vale (vale sempre) e o parâmetro 2 é falso (S3e); logo, nesse único caso, o maior parâmetro válido é 1, acima do k − 1 = 0 do teorema;
- para k ≥ 2 não provei nem refutei que algum parâmetro maior que k − 1 valha.

Portanto não há, no meu parecer, prova geral de otimalidade nem de não otimalidade. O-4 passa a ler-se: "o parâmetro k − 1 é vácuo para k ≤ 2; o módulo não reivindica otimalidade; a questão fica em aberto fora de k = 1".

## 4. Veredito atualizado

| Eixo | 62-QA1 | Depois deste adendo |
|---|---|---|
| Custódia | PASS | PASS |
| Execução | PASS | PASS (inalterado; nada foi reexecutado) |
| Matemática | PASS | PASS (inalterado) |
| Documentação | PASS parcial, D-1 pendente | **PASS**, com P-1 a P-5 recomendadas ao construtor |
| Global | PASS NO ESCOPO, com pendência documental | **PASS NO ESCOPO** |

Limitações anteriores, todas mantidas: independência de execução sem cegamento (mesma família de modelos, exposição prévia aos números de referência); assinatura do commit presente e não autenticada; dependências de cache pré-compilado; uma bancada, uma versão de Lean; alcance restrito ao que os módulos enunciam — nada sobre volume infinito, contínuo ou gap de massa. Este adendo não aprova integração; registra o exame documental.

## 5. Preservação

Conferido ao emitir: `RELATORIO_62-QA1.md` `fb359b8c…3bce` e `QA1_62_evidence.zip` `a7bd100e…d115` inalterados; `RELATORIO_62-L.md` não modificado; candidato e worktree intocados; nenhuma escrita remota.

**HARD STOP.**
