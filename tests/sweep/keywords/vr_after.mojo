def f(*xs: Int, y: Int, z: Int = 5):
    print(len(xs), y, z)


def main():
    f(z=1, y=2)
    f(1, 2, 3, y=4)
