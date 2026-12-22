def g(x: Float64):
    print(x)


def main():
    var c = True
    g(1 if c else 2.5)
