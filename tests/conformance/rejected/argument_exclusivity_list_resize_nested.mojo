def main():
    var xss: List[List[Int]] = [[1], [2, 3]]
    xss[0].resize(2, xss[1][0])
    print(len(xss[0]), xss[0][1])
