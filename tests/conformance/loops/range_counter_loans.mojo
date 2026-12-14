def read_pair(ref a: Int, ref b: Int):
    print(a, b)


def main():
    for k in range(2):
        read_pair(k, k)
        read_pair(k^, k)
