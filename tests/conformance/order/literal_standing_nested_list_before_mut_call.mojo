def bump(mut v: List[Int]) -> Int:
    v.append(2)
    return 0

def main():
    var v: List[Int] = [1]
    var l: List[List[Int]] = [[v[0]], [bump(v)]]
    print(len(l))
