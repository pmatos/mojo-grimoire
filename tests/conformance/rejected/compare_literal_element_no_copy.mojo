def main():
    var xs: List[Int] = [1]
    var ys: List[Int] = [2]
    print(xs == [ys.copy() + ys.copy()])
