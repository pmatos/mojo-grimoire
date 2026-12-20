def eq[T: Equatable](x: T, y: T) -> Bool:
    return x == y


def main():
    print(eq(3, 4), eq(5, 5))
