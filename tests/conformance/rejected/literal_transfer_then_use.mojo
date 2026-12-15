# A literal leaves the places that its elements transfer uninitialized.
def size(a: List[List[Int]]) -> Int:
    return len(a)


def main():
    var b: List[Int] = [1, 2]
    var q: List[List[Int]] = [b^]
    print(q)
    print(b)
