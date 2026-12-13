def mean(samples: List[Int], weights: List[Int]) -> Float64:
    var total = 0.0
    var weight = 0
    for i in range(len(samples)):
        total += Float64(samples[i] * weights[i])
        weight += weights[i]
    return total / Float64(weight)


def main():
    var samples: List[Int] = [3, 5, 6]
    var weights: List[Int] = [2, 1, 3]
    print(mean(samples, weights))
