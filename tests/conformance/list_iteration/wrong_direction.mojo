def main():
    var xs: List[Int] = [1, 2, 3]
    var it = xs.__iter__()
    it = xs.__reversed__()
    for n in it: print(n)
