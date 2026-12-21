def main():
    var xs = [1, 2, 3]
    xs[0] = 7
    print(xs[0], xs[2], xs == [7, 2, 3])
    for x in xs:
        print(x)
