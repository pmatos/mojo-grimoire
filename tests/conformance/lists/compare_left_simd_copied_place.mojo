def main():
    var x = 1
    var y: List[Int] = [1]
    var rl: List[List[Int]] = [[1]]
    print([y.copy(), [[x, x]]] == rl)
