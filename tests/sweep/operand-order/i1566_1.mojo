def low(mut ys: List[Int]) -> Int:
    ys.append(5)
    return 5

def main():
    var k = 7
    var ys: List[Int] = [0, 0]
    ref r = ys[0]
    k[r][0] = low(ys)
    print(k)
