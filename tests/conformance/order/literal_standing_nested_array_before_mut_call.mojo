def bump(mut v: Array[List[Int], 1]) -> List[Int]:
    v[0].append(2)
    return [0]

def main():
    var v: Array[List[Int], 1] = [[1]]
    var l: List[List[Int]] = [[v[0][0]], bump(v)]
    print(len(l))
