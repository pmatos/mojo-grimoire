def main():
    var xs: List[Int] = [1, 2]
    ref r = xs[0]
    xs.swap_elements(0, 1)
    print(r)
