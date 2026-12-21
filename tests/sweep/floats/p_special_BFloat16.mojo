def show(a: BFloat16, b: BFloat16):
    print(a / b, -a / b, b / b, -(b / b))


def main():
    show(1.0, 0.0)
