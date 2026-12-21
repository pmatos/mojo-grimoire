def main():
    var xs = [3, 1, 2]
    xs[0], xs[1], xs[2] = xs[1], xs[2], xs[0]
    print(xs[0], xs[1], xs[2])
