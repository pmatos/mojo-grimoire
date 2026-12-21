def show(x: Float64):
    print(Bool(x), not x)
    if x:
        print("t")
    else:
        print("f")


def main():
    show(0.0)
    show(-0.0)
    show(0.5)
    var z = 0.0
    show(z / z)
