def main():
    var xs: List[Int] = [1, 2]
    ref r = xs^.__getitem__(0)
    r = 5
    print(xs[0])
