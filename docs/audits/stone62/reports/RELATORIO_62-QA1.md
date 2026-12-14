# RELATÓRIO 62-QA1 — reprodução independente em Lean da Pedra 62 (periodicidade do toro, testemunha de dois sinais, quadrado deslocado)

Data (UTC): 2026-12-14. Alvo: candidato local `c262bfc335b157b3318ef1764905b427bedb8d54` (`stone62`), pai único `ecc2e892f86ee37575785ac92c654ff510534381` (v61, tag `zenodo-v61`).

## 0. Veredito

| Eixo | Veredito | Base |
|---|---|---|
| Custódia | **PASS** | manifestos 15/15 e 41/41; candidato reconstruído pelo bundle sobre o pai exato; diff byte-idêntico; base e tag lidas no remoto |
| Execução | **PASS** | rebuild limpo próprio: 125 Built únicos / 0 Replayed, 0 erros, 114 avisos = baseline QA1-61, 0 nos três módulos; 509 saídas de axiomas auditadas por nome e origem |
| Matemática | **PASS** | os quatro eixos da fita reobtidos por testes próprios; nenhum defeito encontrado |
| Documentação | **PASS PARCIAL — uma pendência** | `RELATORIO_62-L.md` não chegou e não foi examinado; o restante confere, com as observações do §6 |
| **Global** | **PASS NO ESCOPO, com pendência documental** | alcance: código, build, certificados e evidências do ZIP do construtor; fora do alcance: o relatório da construção |

Executei Lean e recompus o alvo; a palavra "reprodução" se aplica. O veredito não se apoia em contagens do construtor.

## 1. Identidade, informação prévia e o que foi feito

- Auditor: Claude, modelo configurado `claude-fable-5-2` (o modelo que atende cada turno pode diferir); sessão `session_01KpRqfAYRvBbhSFLQNwVLmV`, a mesma das QA1 60 e 61. O construtor declara Claude Fable 5.1, sessão `session_01SoPXJpDY3ddGcqWiSeimbQ`. Mesma família, instância distinta.
- **Independência de execução, não cegamento.** Informação prévia: auditei as Pedras 52–61 e conheço a biblioteca. Antes do meu build li a fita, `CUSTODIA.md`, `RECONSTRUIR.md`, os três módulos e a mensagem do commit; a fita e a mensagem já trazem os números de referência (125/0, 114, 509, 76).
- Não li parecer de outro revisor sobre esta pedra.
- Primeira passagem congelada em `PRELIMINARY_CONCLUSIONS_first_pass.md` antes de abrir o conteúdo de `SEGUNDA_PASSAGEM`. Até então, daquele material, só calculei hashes e listei nomes.
- Somente leitura sobre o candidato: nenhuma edição, commit, push, PR, CI remoto, tag, Release ou Zenodo. Push desabilitado no clone. Nenhum olean do construtor foi usado.

## 2. Custódia

| Item | Referência | Observado |
|---|---|---|
| ZIP de transporte | — | 3.424.274 bytes, SHA-256 `912b063128b4dfe0074631d1f5011e4af042c4a5ca7e6df9d0be61fabe92206f`; 16 arquivos, CRC OK, caminhos seguros e únicos |
| `MANIFESTO_SHA256.txt` | sem auto-inclusão | 15/15, cobertura exata |
| `STONE62L_evidence.zip` | 746.622 B, `bbca1641…3e98` | igual; 49 entradas (42 arquivos + 7 diretórios), CRC OK, sem duplicatas, caminhos seguros |
| Manifesto interno `SHA256SUMS_62L.txt` | 41/41 | 41/41, cobertura exata, sem auto-inclusão |
| Cópias avulsas | = internas | bundle, diff, três `.lean` e `lakefile.toml` idênticos às cópias de `git/` e `src/` |
| Bundle | 15.102 B, `d0de268e…fefb` | igual; `git bundle verify` OK |
| Diff | 55.796 B, `0347bedd…8630` | igual, e o diff reproduzido é **byte-idêntico** |
| Candidato / pai único | `c262bfc3…` / `ecc2e892…` | iguais |
| Árvores raiz / Phase3 / LatticeGauge | `ae040ff8…` / `0c19bd13…` / `4234b50e…` | iguais |
| Quatro blobs, modo 100644 | `5ef6516c…`, `6b04549c…`, `99142836…`, `8ed0d64d…` | iguais |
| Diff | +976/−1 | +479, +274, +222 nos três módulos novos; +1/−1 no `lakefile.toml` (três globs acrescentados ao fim); `git diff --check` limpo |
| Módulos anteriores | 122 intactos | árvore de `LatticeGauge` idêntica à da base fora dos três arquivos; nenhum outro caminho alterado |
| Manifesto Lake, toolchain | `c376bbe9…`, 4.15.0 | iguais às cópias em `FONTES/` e ao candidato |

Remoto, lido hoje sem escrita: `refs/heads/main` = `refs/tags/zenodo-v61` = `ecc2e892…`. A ponta atual da `main` coincide com a base; não troquei de base. Nenhuma ref `stone62` remota. Usei meu clone autêntico para o pai e conferi o pack auxiliar: mesma árvore `e24d1d43…` e mesmo objeto de commit.

Assinatura: `gpgsig` SSH **presente** no objeto do candidato; `git verify-commit` falha por falta de `allowedSignersFile`. A identidade do signatário **não foi autenticada**.

`RELATORIO_62-L.md`: não está no ZIP interno e não chegou avulso. Ausência programada segundo a fita; ver §6.

## 3. Execução

Bancada: o contêiner das QA1 60/61. Lean 4.15.0 (`11651562caae`), Lake 5.0.0. Manifesto `c376bbe9…1227` igual antes das dependências, antes e depois do build; sem `lake update`. Dependências: `.lake/packages` copiado do worktree da QA1-61 desta bancada (cache comunitário da Mathlib de 22/11); 9/9 revisões iguais ao manifesto, limpas; não recompiladas do fonte. Sem oleans prévios do projeto.

Build: um único `lake build` integral em `Phase3`, primeira e única tentativa, 14:20:25Z → 14:33:11Z, retorno 0, 766 s. Log com SHA-256 `448b494f128f5b0aadfc79ee20f0c0e1a824d0819470f02d10eda15704c43074`.

| Medida | Referência | Observado |
|---|---|---|
| Módulos do projeto | 125 / 0 | 125 Built, 125 únicos, 0 Replayed |
| Dependências | à parte | 0 Built / 0 Replayed |
| Erros | 0 | 0 |
| Avisos do projeto | 114 herdados | 114 = 114, multiconjunto de blocos completos igual à baseline; 113 pares arquivo:linha |
| Avisos nos três módulos | 0 | 0 |
| Oleans | — | 125, nenhum anterior ao início |

Baseline QA1-61 da árvore-base: `docs/audits/stone61/SHA256SUMS.txt` 12/12; `QA1_61_evidence.zip` `a93cb252…19fd` com manifesto interno 50/50; log `63b624ec…402d`.

**Saídas de axiomas, por nome e origem** (script `analyze_build.py`; reconhece lista em uma linha, lista multilinha até o colchete, "does not depend on any axioms" e nomes com apóstrofo):

| | Valor |
|---|---|
| Saídas / nomes distintos / duplicatas | 509 / 509 / nenhuma |
| Multilinha / com apóstrofo / sem axiomas | 165 / 3 / 2 |
| Axioma fora de {`propext`, `Classical.choice`, `Quot.sound`} | nenhum |
| `sorryAx` | 0 |
| Nomes esperados dos três módulos | 76 esperados, 76 presentes, cada um exatamente uma vez, emitidos pelo módulo correto (12 + 35 + 29) |
| Conjuntos nas 76 novas | tripla completa 55; {`propext`, `Quot.sound`} 18; {`propext`} 1; vazio 2 |
| As 433 anteriores | todas a tripla completa |

**Os seis `abbrev` sem comando** (`dir0`, `dir1`, `dir2`, `sq`, `sqSupport`, `sqShift`): verifiquei por fora, em `tests/s0_certificates.lean`. Resultado **da QA1, não dos módulos**: os seis dependem de `[propext, Quot.sound]`.

Higiene (código, depois do cabeçalho de cada módulo): 0 ocorrências de `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `implemented_by`, `set_option`, `maxHeartbeats`, `partial`, `nolint`, `@[simp]`, `example`, `#check`, `#eval`, `#synth`. As únicas ocorrências de `sorry` e `native_decide` são a linha "Hygiene:" de cada cabeçalho, em comentário.

Contagens pelo método do README: candidato 125 módulos / 41.783 linhas / 2.026 linhas de declaração / 509 comandos; base 122 / 40.808 / 1.949 / 433.

## 4. Matemática

Li os três módulos inteiros (222 + 479 + 274 linhas). Testes próprios em `tests/`, fora da árvore, importando a API final; todos fecham com retorno 0 e 0 avisos. Para cada eixo digo se **rederivei**, **instanciei** ou apenas **li**; a matriz de declarações traz isso por declaração.

**1. Volta inteira.**
- Orientação: `translate d U ℓ = U (shift ℓ.1 d, ℓ.2)` por `rfl`; numa ligação concreta de N = 5 a coordenada 4 dá a volta para 0 (cálculo do kernel). *Instanciei, com cálculo independente.*
- Retorno após N passos e resíduo não nulo com mais de uma volta (13 = 3 + 2·5): teoremas instanciados e conferidos por cálculo numa ligação; 3 passos não são a identidade. *Instanciei.*
- Nulidade: lema próprio — uma quantidade que não muda ao longo de k + jN e é dominada por Cc·e^{−m(k+jN)} é zero. Com ele reobtive a direção direta da equivalência e, com constante zero, a volta, sem `hasLatticeMassGap_iff` nem `truncatedCorrelation_translate_periodic`. *Rederivei.*
- Regime: minha prova da obstrução usa β, χ e μm gerais, só com `Group G` e `MeasurableSpace G`. Não depende do regime analítico da v50.
- Assinatura de `HasLatticeMassGap`: `0 < m ∧ ∀ (x : Site N) (p : List Step) (d : Dir), ∃ Cc, ∀ k, |corr| ≤ Cc·e^{−m·k}`. O quantificador cobre **todo** `p : List Step`, fechado ou não; extraí a cota para um caminho aberto de um passo. *Li e instanciei.*

**2. Sinais.**
- Lei: massa 1/2 em cada sinal, total 1. O flip inverte uma ligação e fixa as demais. *Instanciei.*
- Variância 1 a partir dos dois momentos, e refutação do predicado por duas rotas (corolário geral do candidato; obstrução própria), sem usar a refutação final como premissa. *Rederivei.*
- N = 2 (mínimo): refutação instanciada. N = 4: a correlação em k = 4 e em k = 8 volta a valer 1 — não decai. Não deduzi nada para 0 < k < N.
- N = 1: o laço é constante 1, **não** é ímpar sob o flip e tem variância 0. A hipótese 2 ≤ N é realmente usada. *Rederivei, com contraexemplo próprio.*
- Escopo das instâncias: ver O-1 e O-2 no §6.

**3. Geometria que discrimina.**
- Caminho 0–1 (por `rfl`), fim do caminho, holonomia, as quatro ligações do suporte e a translação na direção 2. *Instanciei; pertinência provada por mim.*
- Separação: reobtive `WalkBarrierSeparated … (k − 1)` para 2k ≤ N a partir dos lemas de caminhada e de um lema próprio sobre negação, sem `walkBarrierSeparated_sq` nem `walkBarrierSeparated_sq_half`. *Rederivei.*
- N = 8, k = 4, coordenada inicial 7: chegada 3, disjunção, parâmetro 3; esse parâmetro força toda caminhada a ter comprimento ≥ 2. N = 7, k = 3: chegada 1, disjunção, parâmetro 2.
- **Por que n = 1 sozinho não testa o comprimento:** a definição pede n ≤ comprimento + 1, e 1 ≤ comprimento + 1 vale sempre. Provei `WalkBarrierSeparated R₁ R₂ 1` para **quaisquer** regiões. O primeiro parâmetro com conteúdo é n = 2, isto é, k = 3.
- Volta inteira (k = N) e k = 0: os suportes coincidem; provei a falha da disjunção.
- Separação excessiva refutada com caminhada construída: em k = 1 a plaqueta (x, 0, 2) toca os dois suportes, e a caminhada de comprimento 0 refuta o parâmetro 2.
- Além da meia-volta (N = 8, k = 7) a conclusão k − 1 é **falsa**, pelo mesmo tipo de caminhada. A hipótese 2k ≤ N é realmente usada. Estas são refutações por testemunha, não metas abertas.

**4. Constante uniforme.**
- Quatro ligações: cota própria. N = 1 tem 2 ligações; N = 2 tem 4. *Rederivei.*
- Reobtive 3·e^{48/113}·e^{−(k−1)/2} a partir do teorema da v50 e dos lemas locais, sem as duas estimativas finais da 62, com o expoente escrito em ℝ. *Rederivei.*
- Aritmética: 6·(4+4)/113 = 48/113; o expoente é ≤ 0; `((k−1 : ℕ) : ℝ) = k − 1` sob 1 ≤ k (em k = 0 a subtração em ℕ truncaria para 0, caso excluído).
- Onde entra cada hipótese: 1 ≤ k e k < N (de 2k ≤ N) → disjunção; 2k ≤ N → separação; 0 ≤ β ≤ 1/40000, χ mensurável com |χ| ≤ 1 e as estruturas sobre G e μm → o teorema da v50, e só ele. Nenhuma hipótese geométrica extra; o funcional é o par do próprio predicado com p = `sqLoop` e d = `dir2`.
- **Alcance da uniformidade:** constantes independentes de N, x e k para a família de quadrados especificada, até a meia-volta. Não há prova de convergência em volume, de limite contínuo nem de gap espectral.

## 5. Contagens — 82, 77 e 76 não são a mesma coisa

| Contagem | Valor | Quem fica de fora |
|---|---|---|
| Declarações | 82 (63 `theorem`, 6 `abbrev`, 6 `def`, 1 `noncomputable def`, 1 `instance`, 5 `scoped instance`) | — |
| Linhas casadas pela regex do README | 77 (12 + 41 + 24) | as 5 `scoped instance` |
| Comandos `#print axioms` | 76 (12 + 35 + 29) | os 6 `abbrev` |

As linhas de declaração sobem 1.949 → 2.026 (+77) e os comandos 433 → 509 (+76), coerentes.

## 6. Segunda passagem

**Confere com a minha execução:**
- Log final do construtor (`263c8ed5…`): 125 Built únicos / 0 Replayed; o mapa nome → conjunto de axiomas das 509 saídas é idêntico ao meu; 114 blocos de aviso iguais à baseline. Os logs das tentativas 1 e 2 do rebuild limpo também fecham com as mesmas contagens.
- Diferença de ambiente: o construtor tem dependências compiladas do fonte (1.332 Replayed, 4.599 blocos de aviso de dependências); eu uso cache (0 e 0). Não afeta o projeto.
- `tests/T62L_api_tests.lean` (`df8e98f2…`) reexecutado: retorno 0, 0 erros, 0 avisos, saída idêntica a `logs/tests_attempt3.log`. **As 10 certidões são do construtor.**
- Matriz de declarações do construtor: 82 linhas; nome e tipo conferem na linha indicada; colunas de regex (77), comando (76) e certificado batem com o fonte e com o meu rebuild.
- Viabilidade: ZIP com manifesto 17/17. Dos 82 blocos, 58 aparecem literalmente nos arquivos da 62-A; em `hasLatticeMassGap_iff` a única diferença é um comentário removido. Os demais 23 diferem no texto e não os adjudiquei — a prova é a do candidato, que compilei.
- Refs: `stone62` só local; ausente no remoto antes e depois (arquivos idênticos; minha leitura hoje confirma).

**Divergências e lacunas documentais:**

| # | Onde | O que |
|---|---|---|
| D-1 | `RELATORIO_62-L.md` | **Pendente.** Não chegou; não li nem citei. Referência comunicada e não recomputada: 10.687 bytes, `d25ce0d7…a578`. |
| D-2 | `evidence/signatures_checked.txt` | Tem 18 assinaturas; o teste faz 19 `#check` e o log traz 19 saídas. Falta `not_hasLatticeMassGap_signs_four`, a única impressa sem `@` inicial. A verificação foi feita; o arquivo-resumo está incompleto. |
| D-3 | Testes T2c/T2d do construtor | Verificam `WalkBarrierSeparated … 1` (N = 4, k = 2). O parâmetro 1 vale para quaisquer regiões, então esses testes não exercitam comprimento. Limite dos testes, não defeito do candidato; meus S3f–S3h cobrem. |

**Observações sobre o candidato (não são defeitos):**

- **O-1.** Fora do escopo `SignWitness`, Lean encontra para ℤˣ a instância da Mathlib `Units.instMeasurableSpace`, não a do candidato (`⊤`). São termos distintos. Provei que denotam a **mesma σ-álgebra**, logo a testemunha é a mesma instância matemática; a diferença é de elaboração. O cabeçalho do módulo não menciona a coexistência.
- **O-2.** `instIsProbabilityMeasureSignLaw` é instância **global**, não `scoped`, ao contrário das cinco de σ-álgebra e mensurabilidade. É específica de `signLaw` e inofensiva, mas o cabeçalho fala em "instâncias de escopo explícito" sem distinguir.
- **O-3.** `SignWitness.flip` fica ambíguo com `_root_.flip` quando o namespace é aberto; precisei qualificar nos meus testes.
- **O-4.** O parâmetro n = k − 1 é vácuo para k ≤ 2. O módulo já declara que a perda de uma unidade não é ótima; meu S3e mostra que em k = 1 o parâmetro 2 é falso.
- **O-5.** Conta minha, fora do Lean: como |corr| ≤ 2 trivialmente, a cota 3·e^{48/113}·e^{−(k−1)/2} só fica abaixo de 2 a partir de k = 3 (≈ 4,59 em k = 1; ≈ 2,78 em k = 2; ≈ 1,69 em k = 3).

## 7. Tentativas e limitações

- Tentativas minhas, preservadas em `tests/attempts/`: `s1` falhou na primeira execução com 4 erros (o `flip` ambíguo de O-3); `s2b` precisou de três tentativas até a prova da σ-álgebra. O build e os demais testes fecharam na primeira.
- Assinatura do commit presente, não autenticada.
- Dependências de cache pré-compilado, não recompiladas do fonte.
- Mesma família de modelos, com exposição prévia aos números de referência.
- Uma bancada, uma versão de Lean.
- Não auditei a relevância física; só o que os módulos enunciam e provam. Nada aqui diz respeito a volume infinito, limite contínuo ou gap de massa.

## 8. Preservação

Reconferido ao final: candidato `c262bfc3…`, pai `ecc2e892…`, árvore raiz `ae040ff8…`; worktree limpo; manifesto `c376bbe9…`; `origin/main` = `zenodo-v61` = base; nenhuma ref remota `stone62`; push desabilitado; ZIP de transporte intacto (`912b0631…`). Nenhuma escrita remota. Não integrei e não iniciei o ensaio da janela comum.

**HARD STOP no SHA auditado `c262bfc335b157b3318ef1764905b427bedb8d54`.**
