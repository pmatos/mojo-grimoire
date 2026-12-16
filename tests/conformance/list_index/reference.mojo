def main() raises:
    var xs: List[Int] = [1, 2, 3]
    ref a = xs.index(1)
    a = 3
    print(a)
