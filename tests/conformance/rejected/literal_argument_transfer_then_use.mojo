# A literal argument leaves the places that its elements transfer uninitialized.
def size(a: List[List[Int]]) -> Int:
    return len(a)


def main():
    var b: List[Int] = [1, 2]
    print(size([[b[0]], b^]))
    print(b)
