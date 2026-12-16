def main():
    var xs: List[Int] = [1, 2, 3]
    var it = xs^.__iter__()
    for n in it^.__iter__(): print(n)
