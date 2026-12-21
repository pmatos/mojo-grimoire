def main():
    var xs = [(1, 2), (3, 4)]
    for ref p in xs:
        p[0] += 1
    print(xs)
