def sample(values: List[Int], stride: Int):
    for i in range(0, len(values), stride):
        print("out", i, values[i])
    for j in range(len(values) - 1, -1, -stride):
        print("back", j, values[j])


def main():
    var path: List[Int] = [12, 19, 20, 33, 41]
    sample(path, 2)
    sample(List[Int](), 1)
