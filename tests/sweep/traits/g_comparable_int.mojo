def lt[T: Comparable](x: T, y: T) -> Bool:
    return x < y


def main():
    print(lt(3, 4), lt(5, 5))
