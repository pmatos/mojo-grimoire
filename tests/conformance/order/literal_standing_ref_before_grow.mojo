def same(ref x: Int) -> ref [x] Int:
    return x

def grow(mut v: List[Int]) -> List[Int]:
    v.append(9)
    return [0]

def main():
    var v: List[Int] = [1]
    var q: List[List[Int]] = [[same(v[0])], grow(v)]
    print(q)
