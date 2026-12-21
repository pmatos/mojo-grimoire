def show(x: Float64, c: Bool):
    if c:
        print(Int8(x))
    else:
        print("skip")


def main():
    show(1e10, False)
    show(12.5, True)
