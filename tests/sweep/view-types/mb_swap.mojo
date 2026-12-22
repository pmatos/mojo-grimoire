def main() raises:
    var xs: List[Int] = [1, 2, 3]
    var a = xs[0:]
    a.swap_elements(0, 2)
    print(xs)
