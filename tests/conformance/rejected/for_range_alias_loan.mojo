def read_pair(ref a: Int, ref b: Int):
    print(a, b)


def main():
    for k in range(2):
        ref a = k
        ref b = a
        read_pair(a, b)
