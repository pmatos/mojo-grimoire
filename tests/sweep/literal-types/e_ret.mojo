def f() -> Int8:
    return 200


def g() -> List[Float64]:
    return [1, 2]


def h() -> Float32:
    return 1 / 3


def main():
    print(f(), g(), h())
