def main():
    var xs: List[Int] = [1, 2]
    var t = xs != [[xs[0], 1]]
    var ys: List[List[Int]] = [[1], [2]]
    print(not ([[[], []]] != ys))
