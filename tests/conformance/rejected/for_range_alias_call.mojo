def identity(ref x: Int) -> ref[x] Int:
    return x


def main():
    for k in range(2):
        ref other = identity(k)
        other = 9
        print(k)
