def main():
    var xs: List[Int] = [1, 2, 3]
    for x in xs:
        ref y = x
        y += 1
    print(xs)
