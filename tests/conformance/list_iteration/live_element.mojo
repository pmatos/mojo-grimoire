def main():
    var xs: List[Int] = [1, 2, 3]
    for x in xs:
        print(x, xs[0])
        xs[0] = 9
        print(x, xs[0])
