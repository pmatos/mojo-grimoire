def bump(mut k: Int) -> Int:
    k += 1
    return k


def first(a: List[Int], b: Int) -> ref[a] List[Int]:
    return a

def main():
    var k = 1
    print(first([k, 8], bump(k)))   # bump adds 1 to k
