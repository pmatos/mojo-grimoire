def main():
    var xs: List[Int] = [1, 2, 3]
    var ys: List[Int] = [4, 5]
    var it = xs.__iter__()
    it = ys.__iter__()
    for n in it: print(n)
