# A literal is built before the next one among the same elements reads a place.
def size(a: List[List[Int]]) -> Int:
    return len(a)


def main():
    var b: List[Int] = [1, 2]
    var q: List[List[List[Int]]] = [[b^], [[len(b)]]]
    print(q)
